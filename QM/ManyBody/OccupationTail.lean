/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.NaturalOrbitals
import Mathlib.Order.Interval.Finset.Fin

/-!
# A pure-state bound on the tail of the occupation spectrum

## Main results

* `naturalOccupation_le_sum_tail` bounds the (N+1)-st natural occupation by the sum below it.
* `occupation_le_sum_compl` gives the bound for any set of N+1 natural orbitals.
* `sum_naturalOccupations_skip_last_le` bounds the sum after replacing the N-th occupation
  among the first N by the (N+1)-st.
-/

namespace QM.ManyBody

open Matrix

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

/-- The restriction to a subspace of N+1 modes has an empty orbital in that subspace. -/
private lemma exists_annX_restriction_eq_zero {d N : ℕ} {Ψ : Fock d} (hΨ : IsNState N Ψ)
    (S : Finset (Fin d)) (hS : S.card = N + 1) :
    let Φ : Fock d := WithLp.toLp 2 fun s => if s ⊆ S then Ψ s else 0
    ∃ x : Fin d → ℂ, x ≠ 0 ∧ (∀ i ∉ S, x i = 0) ∧ annX x Φ = 0 := by
  dsimp only
  let a (i : Fin d) : ℂ := if i ∈ S then jwSign i (S.erase i) * Ψ (S.erase i) else 0
  let Ω : Fock d := EuclideanSpace.single S 1
  let Φ : Fock d := WithLp.toLp 2 fun s => if s ⊆ S then Ψ s else 0
  have hΦ : Φ = annX a Ω := by
    ext s
    change (if s ⊆ S then Ψ s else 0) = _
    simp only [annX, _root_.sum_apply, _root_.smul_apply]
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul]
    have hentry (i : Fin d) : annOp i Ω s =
        if i ∉ s ∧ insert i s = S then jwSign i s else 0 := by
      change (ann i *ᵥ Pi.single S 1) s = _
      rw [ann_mulVec]
      by_cases h : i ∉ s <;> simp [h, Pi.single_apply, mul_ite]
    simp_rw [hentry]
    by_cases h : ∃ i : Fin d, i ∉ s ∧ insert i s = S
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
    · have hcard : s ⊆ S → s.card ≠ N := by
        intro hs hc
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
  · obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    refine ⟨Pi.single j 1, ?_, ?_, ?_⟩
    · intro he
      simpa using congrFun he j
    · intro i hi
      apply Pi.single_eq_of_ne
      rintro rfl
      exact hi hj
    · change annX _ Φ = 0
      simp [hΦ, ha, annX]
  · refine ⟨a, ha, fun i hi => ite_eq_right hi, ?_⟩
    change annX a Φ = 0
    rw [hΦ, annX_twice]

/-- If every orbital supporting a nonzero annihilator has occupation at least `l`, the
weight discarded by a projection it annihilates must be at least `l`. -/
private lemma occupation_le_residual {d : ℕ} {Ψ Φ : Fock d} {n : Fin d → ℝ}
    (hd : rdm1 Ψ = diagonal fun i => (n i : ℂ)) {x : Fin d → ℂ} (hx : x ≠ 0)
    (hz : annX x Φ = 0) {l : ℝ} (hl : ∀ i, x i ≠ 0 → l ≤ n i) :
    l ≤ ‖Ψ - Φ‖ ^ 2 := by
  have hquad := congrArg Complex.re (quad_rdm1 Ψ x)
  have hinner (v : Fock d) : (inner ℂ v v).re = ‖v‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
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
    rw [← EuclideanSpace.norm_sq_eq (WithLp.toLp 2 x : EuclideanSpace ℂ (Fin d))]
    exact sq_pos_of_pos (norm_pos_iff.mpr (fun h => hx (congrArg WithLp.ofLp h)))
  apply le_of_mul_le_mul_left _ hwpos
  calc
    w * l ≤ ∑ i, ‖x i‖ ^ 2 * n i := by
      dsimp [w]; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : x i ≠ 0
      · exact mul_le_mul_of_nonneg_left (hl i hi) (sq_nonneg _)
      · simp [not_ne_iff.mp hi]
    _ = ‖annX x (Ψ - Φ)‖ ^ 2 := by rw [hw, map_sub, hz, sub_zero]
    _ ≤ w * ‖Ψ - Φ‖ ^ 2 := norm_annX_sq_le _ _

/-- Lower bounds on occupations in a set of N+1 natural orbitals bound the total
occupation outside that set from below. -/
theorem occupation_le_sum_compl {d N : ℕ} {Ψ : Fock d} (hΨ : IsNState N Ψ)
    {n : Fin d → ℝ} (hd : rdm1 Ψ = diagonal fun i => (n i : ℂ))
    (S : Finset (Fin d)) (hS : S.card = N + 1) {l : ℝ} (hl : ∀ i ∈ S, l ≤ n i) :
    l ≤ ∑ j ∈ Sᶜ, n j := by
  let Φ : Fock d := WithLp.toLp 2 fun s => if s ⊆ S then Ψ s else 0
  obtain ⟨x, hx, hs, hz⟩ := exists_annX_restriction_eq_zero hΨ S hS
  change annX x Φ = 0 at hz
  have htail : ‖Ψ - Φ‖ ^ 2 ≤ ∑ j ∈ Sᶜ, n j := by
    have hd' (i) : n i = ∑ s, if i ∈ s then ‖Ψ s‖ ^ 2 else 0 := by
      simpa [hd] using rdm1_diag_re Ψ i
    simp_rw [hd']
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_comm]
    refine Finset.sum_le_sum fun s _ => ?_
    change ‖Ψ s - (if s ⊆ S then Ψ s else 0)‖ ^ 2 ≤ _
    by_cases h : s ⊆ S
    · simp only [ite_eq_left h, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      exact Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
    · obtain ⟨j, hjs, hjS⟩ := Finset.not_subset.mp h
      simpa only [h, hjs, ite_true, ite_false, sub_zero] using
        (Finset.single_le_sum (f := fun i => if i ∈ s then ‖Ψ s‖ ^ 2 else 0)
          (fun i _ => by split_ifs <;> positivity) (Finset.mem_compl.mpr hjS))
  exact (occupation_le_residual hd hx hz (fun i hi => hl i (by
    by_contra hn
    exact hi (hs i hn)))).trans htail

/-- The (N+1)-st largest natural occupation is bounded by the sum of all smaller
occupations, with multiplicity. -/
theorem naturalOccupation_le_sum_tail {d N : ℕ} {Ψ : Fock d} (hΨ : IsNState N Ψ) (h : N < d) :
    let n (i : Fin d) := (rdm1_isHermitian Ψ).eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm i)
    let k : Fin d := ⟨N, h⟩
    n k ≤ ∑ j ∈ Finset.Ioi k, n j := by
  let k : Fin d := ⟨N, h⟩
  have hc : (Finset.Iic k)ᶜ = Finset.Ioi k := by ext; simp
  obtain ⟨u, hu, hd⟩ := exists_sorted_natural_orbitals Ψ
  simpa only [hc] using occupation_le_sum_compl (hΨ.modeRotOp hu) hd (Finset.Iic k)
    (Fin.card_Iic k) (fun i hi =>
      (rdm1_isHermitian Ψ).eigenvalues₀_antitone (show i ≤ k from Finset.mem_Iic.mp hi))

/-- With N−1 orbitals occupied, at most one more fermion can occur. Among any two
remaining natural orbitals some linear combination annihilates this component.
The probability that a core orbital is empty bounds its occupation from above. -/
theorem min_occupation_le_sum_holes {d N : ℕ} {Ψ : Fock d} (hΨ : IsNState N Ψ)
    {n : Fin d → ℝ} (hd : rdm1 Ψ = diagonal fun i => (n i : ℂ))
    (S : Finset (Fin d)) (hN : S.card + 1 = N) {i j : Fin d}
    (hi : i ∉ S) (hj : j ∉ S) (hij : i ≠ j) :
    min (n i) (n j) ≤ ∑ k ∈ S, (1 - n k) := by
  let Φ : Fock d := WithLp.toLp 2 fun s => if S ⊆ s then Ψ s else 0
  have hoff {k : Fin d} (hk : k ∉ S) {t : Finset (Fin d)} (ht : t ≠ S) : annOp k Φ t = 0 := by
    change (ann k *ᵥ Φ.ofLp) t = 0
    rw [ann_mulVec]
    by_cases hkt : k ∈ t
    · simp [hkt]
    · rw [ite_eq_left hkt]
      change jwSign k t * (if S ⊆ insert k t then Ψ (insert k t) else 0) = 0
      split_ifs with hsub
      · have hSt : S ⊆ t := fun z hz => (Finset.mem_insert.mp (hsub hz)).resolve_left
            (fun he => hk (he ▸ hz))
        have hc := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hSt, Ne.symm ht⟩)
        rw [isNState_apply_eq_zero hΨ (by rw [Finset.card_insert_of_notMem hkt]; omega), mul_zero]
      · simp
  let α := annOp i Φ S
  let β := annOp j Φ S
  obtain ⟨a, b, hab, hzero⟩ : ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ a * α + b * β = 0 := by
    by_cases h : α = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h]⟩
    · exact ⟨β, -α, Or.inr (neg_ne_zero.mpr h), by ring⟩
  let x : Fin d → ℂ := fun k => (if k = i then a else 0) + (if k = j then b else 0)
  have hx : x ≠ 0 := by
    intro he
    rcases hab with ha | hb
    · exact ha (by simpa [x, hij] using congrFun he i)
    · exact hb (by simpa [x, hij.symm] using congrFun he j)
  have hz : annX x Φ = 0 := by
    have hex : annX x Φ = a • annOp i Φ + b • annOp j Φ := by
      calc
        annX x Φ = ∑ k, x k • annOp k Φ := by
          simp only [annX, _root_.sum_apply, _root_.smul_apply]
        _ = _ := by simp [x, add_smul, ite_smul, Finset.sum_add_distrib]
    rw [hex]
    ext t
    change a * annOp i Φ t + b * annOp j Φ t = 0
    by_cases ht : t = S
    · subst t; exact hzero
    · simp [hoff hi ht, hoff hj ht]
  apply (occupation_le_residual hd hx hz (l := min (n i) (n j)) (fun k hk => by
    by_cases hki : k = i
    · simp [hki]
    by_cases hkj : k = j
    · simp [hkj]
    exact (hk (by simp [x, hki, hkj])).elim)).trans
  have hnorm : ∑ s, ‖Ψ s‖ ^ 2 = 1 := by rw [← EuclideanSpace.norm_sq_eq, hΨ.1]; norm_num
  have hhole (k) : 1 - n k = ∑ s, if k ∈ s then 0 else ‖Ψ s‖ ^ 2 := by
    have hn (k) : n k = ∑ s, if k ∈ s then ‖Ψ s‖ ^ 2 else 0 := by
      simpa [hd] using rdm1_diag_re Ψ k
    rw [← hnorm, hn, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s _
    split_ifs <;> simp
  simp_rw [hhole]
  rw [EuclideanSpace.norm_sq_eq, Finset.sum_comm]
  refine Finset.sum_le_sum fun t _ => ?_
  change ‖Ψ t - (if S ⊆ t then Ψ t else 0)‖ ^ 2 ≤ _
  by_cases ht : S ⊆ t
  · simp only [ite_eq_left ht, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact Finset.sum_nonneg fun k _ => by split_ifs <;> positivity
  · obtain ⟨k, hk, hkt⟩ := Finset.not_subset.mp ht
    simpa only [ht, hkt, ite_true, ite_false, sub_zero] using
      (Finset.single_le_sum (f := fun i => if i ∈ t then 0 else ‖Ψ t‖ ^ 2)
        (fun i _ => by split_ifs <;> positivity) hk)

/-- The first N−1 occupations together with the (N+1)-st have sum at most N−1. -/
theorem sum_naturalOccupations_skip_last_le {d m : ℕ} {Ψ : Fock d} (hΨ : IsNState (m + 1) Ψ)
    (h : m + 1 < d) :
    let n (k : Fin d) := (rdm1_isHermitian Ψ).eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm k)
    (∑ k ∈ Finset.Iio (⟨m, by omega⟩ : Fin d), n k) + n ⟨m + 1, h⟩ ≤ m := by
  let i : Fin d := ⟨m, by omega⟩
  let j : Fin d := ⟨m + 1, h⟩
  let n (k : Fin d) := (rdm1_isHermitian Ψ).eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm k)
  have hij : i < j := Nat.lt_succ_self m
  have hc : (Finset.Iio i).card = m := Fin.card_Iio i
  obtain ⟨u, hu, hd⟩ := exists_sorted_natural_orbitals Ψ
  have ht := min_occupation_le_sum_holes (n := n) (hΨ.modeRotOp hu) hd (Finset.Iio i)
    (by rw [hc]) (i := i) (j := j) (by simp) (by simpa using hij.le) hij.ne
  have hm : n j ≤ n i := (rdm1_isHermitian Ψ).eigenvalues₀_antitone hij.le
  rw [min_eq_right hm, Finset.sum_sub_distrib] at ht
  simp only [Finset.sum_const, nsmul_eq_mul, hc, mul_one] at ht
  change _ + n j ≤ (m : ℝ)
  linarith

end QM.ManyBody
