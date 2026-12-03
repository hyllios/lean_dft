/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.BorlandDennisPairing

/-!
# Borland–Dennis constraints for pure three-fermion states

## Main results

* `borlandDennis_necessary` gives all three pair equalities and the occupation inequality.
* `borlandDennis_inequality` bounds the fourth largest natural occupation by the sum of the
  two smallest for an arbitrary pure three-fermion state in six modes.
* `exists_rdm1_of_borlandDennis` realizes admissible ordered occupation numbers by a pure
  three-fermion state on six modes. Its four configurations differ pairwise in two occupied
  orbitals, so their relative phases do not enter the one-body density matrix.
-/

namespace QM.ManyBody

open Matrix

/-- The determinants 123, 145, 246 and 356 in zero-based orbital indices. -/
def borlandDennisConfig : Fin 4 → Finset (Fin 6) :=
  ![{0, 1, 2}, {0, 3, 4}, {1, 3, 5}, {2, 4, 5}]

private noncomputable abbrev ket (k : Fin 4) : Fock 6 :=
  EuclideanSpace.single (borlandDennisConfig k) 1

private lemma oneBody_transition (k l : Fin 4) (i j : Fin 6) :
    inner ℂ (ket k) (creOp i (annOp j (ket l))) =
      if k = l then (rdm1 (ket k)) i j else 0 := by
  split_ifs with h
  · subst l; rfl
  have hsep : ∀ k l : Fin 4, k ≠ l → ∀ i j : Fin 6,
      insert j ((borlandDennisConfig k).erase i) ≠ borlandDennisConfig l := by decide
  change inner ℂ (ket k)
    (WithLp.toLp 2 (cre i *ᵥ (ann j *ᵥ Pi.single (borlandDennisConfig l) 1))) = 0
  rw [EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.toLp_apply, cre_mulVec]
  split_ifs
  · rw [ann_mulVec]
    split_ifs <;> simp [Pi.single_eq_of_ne (hsep k l h i j)]
  · rfl

/-- Sufficiency of the Borland–Dennis constraints, including zero and degenerate occupations. -/
theorem exists_rdm1_of_borlandDennis (occ : Fin 6 → ℝ) (hord : Antitone occ)
    (h₀ : 0 ≤ occ 5) (_h₁ : occ 0 ≤ 1) (h16 : occ 0 + occ 5 = 1)
    (h25 : occ 1 + occ 4 = 1) (h34 : occ 2 + occ 3 = 1) (hBD : occ 3 ≤ occ 4 + occ 5) :
    ∃ Ψ : Fock 6, IsNState 3 Ψ ∧ rdm1 Ψ = diagonal (fun i => (occ i : ℂ)) ∧
      ∀ s ∉ Set.range borlandDennisConfig, Ψ s = 0 := by
  let u := occ 3
  let v := occ 4
  let w := occ 5
  let p : Fin 4 → ℝ := ![1 - (u + v + w) / 2, (u + v - w) / 2,
    (u + w - v) / 2, (v + w - u) / 2]
  have huv : v ≤ u := hord (by decide : (3 : Fin 6) ≤ 4)
  have hvw : w ≤ v := hord (by decide : (4 : Fin 6) ≤ 5)
  have hu : u ≤ occ 2 := hord (by decide : (2 : Fin 6) ≤ 3)
  have hp (k) : 0 ≤ p k := by
    fin_cases k <;> simp [p, u, v, w] at * <;> linarith
  have hsum : ∑ k, p k = 1 := by simp [p, Fin.sum_univ_succ]; ring
  let a (k : Fin 4) : ℂ := ↑(Real.sqrt (p k))
  have ha (k) : a k * (starRingEnd ℂ) (a k) = (p k : ℂ) := by
    simp [a, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp k)]
  let Ψ := ∑ k, a k • ket k
  have horth : Orthonormal ℂ ket :=
    EuclideanSpace.orthonormal_single.comp _ (by decide : Function.Injective borlandDennisConfig)
  have hcard : ∀ k, (borlandDennisConfig k).card = 3 := by decide
  refine ⟨Ψ, ⟨?_, ?_⟩, ?_, ?_⟩
  · have hnorm : inner ℂ Ψ Ψ = 1 := by
      simp only [Ψ, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        orthonormal_iff_ite.mp horth, Finset.mul_sum]
      simp [mul_ite, ha, ← Complex.ofReal_sum, hsum]
    have hrs : ‖Ψ‖ ^ 2 = 1 := by rw [@norm_sq_eq_re_inner ℂ, hnorm]; rfl
    nlinarith [norm_nonneg Ψ]
  · simp only [Ψ, map_sum, map_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have he := (isNState_single (borlandDennisConfig k)).2
    rw [hcard] at he
    rw [he, smul_comm]
  · have hentry (i j : Fin 6) : rdm1 Ψ i j =
        ∑ k, (p k : ℂ) *
          (diagonal (fun t => if t ∈ borlandDennisConfig k then (1 : ℂ) else 0)) i j := by
      change inner ℂ Ψ (creOp i (annOp j Ψ)) = _
      simp only [Ψ, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left,
        inner_smul_right, oneBody_transition, Finset.mul_sum]
      simp [mul_ite, ← mul_assoc, ha, ket, rdm1_single]
    ext i j
    rw [hentry]
    by_cases hij : i = j
    · subst j
      have hocc : ∑ k, p k * (if i ∈ borlandDennisConfig k then (1 : ℝ) else 0) = occ i := by
        fin_cases i <;> norm_num [Fin.sum_univ_succ, p, u, v, w, borlandDennisConfig] <;> linarith
      simpa only [diagonal_apply_eq, Complex.ofReal_sum, Complex.ofReal_mul, apply_ite,
        Complex.ofReal_one, Complex.ofReal_zero] using congrArg Complex.ofReal hocc
    · simp [hij]
  · intro s hs
    have hn (k : Fin 4) : s ≠ borlandDennisConfig k := fun he => hs ⟨k, he.symm⟩
    change Ψ.ofLp s = 0
    rw [show Ψ.ofLp = _ from WithLp.ofLp_sum _ _ _ _, Finset.sum_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    change a k * (Pi.single (borlandDennisConfig k) 1 : Finset (Fin 6) → ℂ) s = 0
    rw [Pi.single_eq_of_ne (hn k), mul_zero]

/-- Removing the same orbital twice gives zero. -/
private lemma annX_twice {M : ℕ} (a : Fin M → ℂ) (v : Fock M) : annX a (annX a v) = 0 := by
  let t (i j : Fin M) := (a i * a j) • annOp i (annOp j v)
  have ht (i j) : t i j = -t j i := by
    have h := congrArg (fun A : Fock M →L[ℂ] Fock M => A v) (annOp_mul_annOp_add i j)
    change annOp i (annOp j v) + annOp j (annOp i v) = 0 at h
    unfold t
    rw [eq_neg_of_add_eq_zero_left h, smul_neg, mul_comm]
  have h : (∑ i, ∑ j, t i j) = -(∑ i, ∑ j, t i j) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ht j i
  have hz : (2 : ℂ) • (∑ i, ∑ j, t i j) = 0 := by
    rw [two_smul, ← sub_neg_eq_add, ← h, sub_self]
  have happ (w : Fock M) : annX a w = ∑ i, a i • annOp i w := by
    simp only [annX, _root_.sum_apply, _root_.smul_apply]
  rw [happ, happ]
  simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
  exact (smul_eq_zero.mp hz).resolve_left two_ne_zero

/-- A three-particle state restricted to four orbitals is obtained by removing one orbital
from the fully occupied determinant. Consequently some nonzero orbital in those four
annihilates the restriction, including when the restriction vanishes. -/
private lemma exists_annX_restriction_eq_zero {Ψ : Fock 6} (hΨ : IsNState 3 Ψ) :
    let S : Finset (Fin 6) := {0, 1, 2, 3}
    let Φ : Fock 6 := WithLp.toLp 2 fun s => if s ⊆ S then Ψ s else 0
    ∃ x : Fin 6 → ℂ, x ≠ 0 ∧ (∀ i ∉ S, x i = 0) ∧ annX x Φ = 0 := by
  dsimp only
  let S : Finset (Fin 6) := {0, 1, 2, 3}
  let a (i : Fin 6) : ℂ := if i ∈ S then jwSign i (S.erase i) * Ψ (S.erase i) else 0
  let Ω : Fock 6 := EuclideanSpace.single S 1
  let Φ : Fock 6 := WithLp.toLp 2 fun s => if s ⊆ S then Ψ s else 0
  have hΦ : Φ = annX a Ω := by
    ext s
    change (if s ⊆ S then Ψ s else 0) = _
    simp only [annX, _root_.sum_apply, _root_.smul_apply]
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul]
    have hentry (i : Fin 6) : annOp i Ω s =
        if i ∉ s ∧ insert i s = S then jwSign i s else 0 := by
      change (ann i *ᵥ Pi.single S 1) s = _
      rw [ann_mulVec]
      by_cases h : i ∉ s <;> simp [h, Pi.single_apply, mul_ite]
    simp_rw [hentry]
    by_cases h : ∃ i : Fin 6, i ∉ s ∧ insert i s = S
    · obtain ⟨i, hi, he⟩ := h
      rw [Finset.sum_eq_single i]
      · have hs : s ⊆ S := he ▸ Finset.subset_insert i s
        have hiS : i ∈ S := he ▸ Finset.mem_insert_self i s
        have herase : S.erase i = s := by rw [← he, Finset.erase_insert hi]
        simp [hs, hi, he, a, hiS, herase, mul_right_comm, jwSign_mul_self]
      · intro j _ hji
        have hn : ¬(j ∉ s ∧ insert j s = S) := by
          rintro ⟨hj, hjS⟩
          have : j ∈ insert i s := hjS.trans he.symm ▸ Finset.mem_insert_self j s
          exact (Finset.mem_insert.mp this).elim hji hj
        simp [hn]
      · simp
    · have hcard : s ⊆ S → s.card ≠ 3 := by
        intro hs hc
        have hS : S.card = 4 := by decide
        obtain ⟨i, hi⟩ := Finset.sdiff_nonempty_of_card_lt_card (show s.card < S.card by omega)
        obtain ⟨hiS, his⟩ := Finset.mem_sdiff.mp hi
        exact h ⟨i, his, Finset.eq_of_subset_of_card_le (Finset.insert_subset hiS hs)
          (by rw [Finset.card_insert_of_notMem his]; omega)⟩
      simp only [not_exists] at h
      simp only [h, ite_false, mul_zero, Finset.sum_const_zero]
      split_ifs with hs
      · exact isNState_apply_eq_zero hΨ (hcard hs)
      · rfl
  by_cases ha : a = 0
  · refine ⟨Pi.single 0 1, ?_, ?_, ?_⟩
    · intro he
      simpa using congrFun he 0
    · intro i hi
      apply Pi.single_eq_of_ne
      rintro rfl
      exact hi (by decide)
    · change annX _ Φ = 0
      simp [hΦ, ha, annX]
  · refine ⟨a, ha, fun i hi => ite_eq_right hi, ?_⟩
    change annX a Φ = 0
    rw [hΦ, annX_twice]

/-- The nontrivial Borland–Dennis inequality in an ordered natural-orbital basis. -/
theorem borlandDennis_inequality_of_diagonal {Ψ : Fock 6} (hΨ : IsNState 3 Ψ)
    {n : Fin 6 → ℝ} (hd : rdm1 Ψ = diagonal fun i => (n i : ℂ)) (hn : Antitone n) :
    n 3 ≤ n 4 + n 5 := by
  let S : Finset (Fin 6) := {0, 1, 2, 3}
  let Φ : Fock 6 := WithLp.toLp 2 fun s => if s ⊆ S then Ψ s else 0
  obtain ⟨x, hx, hs, hz⟩ := exists_annX_restriction_eq_zero hΨ
  change annX x Φ = 0 at hz
  have htail : ‖Ψ - Φ‖ ^ 2 ≤ n 4 + n 5 := by
    have hd' (i) : n i = ∑ s, if i ∈ s then ‖Ψ s‖ ^ 2 else 0 := by
      simpa [hd] using rdm1_diag_re Ψ i
    rw [EuclideanSpace.norm_sq_eq, hd' 4, hd' 5, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    change ‖Ψ s - (if s ⊆ S then Ψ s else 0)‖ ^ 2 ≤ _
    have hc : ∀ t : Finset (Fin 6), t ⊆ S ∨ 4 ∈ t ∨ 5 ∈ t := by decide
    rcases hc s with h | h | h <;> split_ifs <;> simp_all
  have hquad := congrArg Complex.re (quad_rdm1 Ψ x)
  have hinner (v : Fock 6) : (inner ℂ v v).re = ‖v‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
  rw [hd, hinner] at hquad
  have hw : ∑ i, ‖x i‖ ^ 2 * n i = ‖annX x Ψ‖ ^ 2 := by
    convert hquad using 1
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, mulVec_diagonal]
    apply Finset.sum_congr rfl
    intro i _
    simp [Complex.mul_re, Complex.mul_im, Complex.sq_norm, Complex.normSq_apply]
    ring
  let w := ∑ i, ‖x i‖ ^ 2
  have hwpos : 0 < w := by
    change 0 < ∑ i, ‖x i‖ ^ 2
    rw [← EuclideanSpace.norm_sq_eq (WithLp.toLp 2 x : EuclideanSpace ℂ (Fin 6))]
    exact sq_pos_of_pos (norm_pos_iff.mpr (fun h => hx (congrArg WithLp.ofLp h)))
  apply le_of_mul_le_mul_left _ hwpos
  calc
    w * n 3 ≤ ∑ i, ‖x i‖ ^ 2 * n i := by
      dsimp [w]; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ S
      · exact mul_le_mul_of_nonneg_left (hn (show i ≤ 3 from
          (by decide : ∀ j ∈ S, j ≤ 3) i hi)) (sq_nonneg _)
      · simp [hs i hi]
    _ = ‖annX x (Ψ - Φ)‖ ^ 2 := by rw [hw, map_sub, hz, sub_zero]
    _ ≤ w * ‖Ψ - Φ‖ ^ 2 := norm_annX_sq_le _ _
    _ ≤ w * (n 4 + n 5) := mul_le_mul_of_nonneg_left htail hwpos.le

/-- For every pure three-fermion state in six orbitals, the fourth largest natural occupation
is at most the sum of the fifth and sixth, counting eigenvalues with multiplicity. -/
theorem borlandDennis_inequality {Ψ : Fock 6} (hΨ : IsNState 3 Ψ) :
    let n := (rdm1_isHermitian Ψ).eigenvalues₀
    n 3 ≤ n 4 + n 5 := by
  obtain ⟨u, hu, hd⟩ := exists_sorted_natural_orbitals Ψ
  exact borlandDennis_inequality_of_diagonal (hΨ.modeRotOp hu) hd
    (fun _ _ hij => (rdm1_isHermitian Ψ).eigenvalues₀_antitone hij)

/-- Necessity of all Borland–Dennis occupation constraints for pure three-fermion states.
The eigenvalues are ordered decreasingly and counted with multiplicity. -/
theorem borlandDennis_necessary {Ψ : Fock 6} (hΨ : IsNState 3 Ψ) :
    let n := (rdm1_isHermitian Ψ).eigenvalues₀
    (n 0 + n 5 = 1 ∧ n 1 + n 4 = 1 ∧ n 2 + n 3 = 1) ∧ n 3 ≤ n 4 + n 5 :=
  ⟨borlandDennis_pair_equalities hΨ, borlandDennis_inequality hΨ⟩

end QM.ManyBody
