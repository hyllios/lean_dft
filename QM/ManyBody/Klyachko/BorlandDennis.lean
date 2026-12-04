/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.Klyachko.BorlandDennisPairing
import QM.ManyBody.OccupationTail
import QM.ManyBody.SeparatedConfigurations

/-!
# Borland–Dennis constraints for pure three-fermion states

## Main results

* `borlandDennis_quasipinning` bounds the weight outside 123, 145 and 246 by the occupation
  deficit divided by the middle gap. `borlandDennis_pinning` gives exact support at equality.
* `borlandDennis_necessary` gives all three pair equalities and the occupation inequality.
* `borlandDennis_inequality` bounds the fourth largest natural occupation by the sum of the
  two smallest for an arbitrary pure three-fermion state in six modes.
* `exists_rdm1_of_borlandDennis` realizes admissible ordered occupation numbers by a pure
  three-fermion state on six modes. Its four configurations differ pairwise in two occupied
  orbitals, so their relative phases do not enter the one-body density matrix.
-/

namespace QM.ManyBody.Klyachko

open Matrix

/-- The determinants 123, 145, 246 and 356 in zero-based orbital indices. -/
def borlandDennisConfig : Fin 4 → Finset (Fin 6) :=
  ![{0, 1, 2}, {0, 3, 4}, {1, 3, 5}, {2, 4, 5}]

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
  have hocc (i : Fin 6) :
      ∑ k, p k * (if i ∈ borlandDennisConfig k then (1 : ℝ) else 0) = occ i := by
    fin_cases i <;> norm_num [Fin.sum_univ_succ, p, u, v, w, borlandDennisConfig] <;> linarith
  simpa only [hocc] using exists_rdm1_of_separated_configs borlandDennisConfig (N := 3)
    (by decide) (by decide) p hp hsum

/-- The nontrivial Borland–Dennis inequality in an ordered natural-orbital basis. -/
theorem borlandDennis_inequality_of_diagonal {Ψ : Fock 6} (hΨ : IsNState 3 Ψ)
    {n : Fin 6 → ℝ} (hd : rdm1 Ψ = diagonal fun i => (n i : ℂ)) (hn : Antitone n) :
    n 3 ≤ n 4 + n 5 := by
  let S : Finset (Fin 6) := {0, 1, 2, 3}
  have hc : Sᶜ = {4, 5} := by decide
  have h := occupation_le_sum_compl hΨ hd S (by decide)
    (l := n 3) (fun i hi => hn ((by decide : ∀ j ∈ S, j ≤ 3) i hi))
  simpa [hc] using h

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

-- Remove one coordinate from two orthogonal vectors and apply Cauchy–Schwarz.
private lemma middle_coordinate_bound {ι : Type*} [Fintype ι]
    (v w : EuclideanSpace ℂ ι) (h : inner ℂ v w = 0) (t : ι) :
    ‖w‖ ^ 2 * ‖v t‖ ^ 2 + ‖v‖ ^ 2 * ‖w t‖ ^ 2 ≤ ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
  classical
  let cut (u : EuclideanSpace ℂ ι) := u - EuclideanSpace.single t (u t)
  have hc (u z : EuclideanSpace ℂ ι) :
      inner ℂ (cut u) (cut z) = inner ℂ u z - star (u t) * z t := by
    simp [cut, inner_sub_left, inner_sub_right, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_right, mul_comm]
  have hnorm (u : EuclideanSpace ℂ ι) : ‖cut u‖ ^ 2 = ‖u‖ ^ 2 - ‖u t‖ ^ 2 := by
    have hh := congrArg Complex.re (hc u u)
    simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_apply,
      Complex.mul_re] using hh
  have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) (cut v) (cut w)) 2
  rw [hc, h, zero_sub, norm_neg, norm_mul, norm_star, mul_pow, mul_pow, hnorm, hnorm] at hh
  nlinarith only [hh]

private lemma middle_weights {Ψ : Fock 6} {n : Fin 6 → ℝ}
    (hd : rdm1 Ψ = diagonal fun i => (n i : ℂ)) :
    n 3 * ‖Ψ {0, 1, 2}‖ ^ 2 + n 2 * ‖Ψ {0, 1, 3}‖ ^ 2 ≤ n 2 * n 3 := by
  have hinner (i j : Fin 6) : inner ℂ (annOp i Ψ) (annOp j Ψ) =
      diagonal (fun k => (n k : ℂ)) i j := by
    rw [← inner_creOp]
    exact congrFun (congrFun hd i) j
  have hn (i : Fin 6) : ‖annOp i Ψ‖ ^ 2 = n i := by
    simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using congrArg Complex.re (hinner i i)
  have hw := middle_coordinate_bound (annOp 2 Ψ) (annOp 3 Ψ)
    (by simpa using hinner 2 3) ({0, 1} : Finset _)
  have hann (k : Fin 6) (s : Finset (Fin 6)) : annOp k Ψ s =
      if k ∉ s then jwSign k s * Ψ (insert k s) else 0 := ann_mulVec k _ s
  simpa [hann, hn, jwSign, below, show ({2, 0, 1} : Finset (Fin 6)) = {0, 1, 2} by decide,
    show ({3, 0, 1} : Finset (Fin 6)) = {0, 1, 3} by decide] using hw

/-- The three determinants allowed at saturation, in zero-based orbital indices. -/
def borlandDennisPinned : Finset (Finset (Fin 6)) := {{0, 1, 2}, {0, 3, 4}, {1, 3, 5}}

/-- Quasipinning in ordered nondegenerate natural orbitals. The weight outside the three
pinned determinants is bounded by the Borland–Dennis deficit divided by the middle gap. -/
theorem borlandDennis_quasipinning {Ψ : Fock 6} (hΨ : IsNState 3 Ψ)
    {n : Fin 6 → ℝ} (hd : rdm1 Ψ = diagonal fun i => (n i : ℂ)) (hn : StrictAnti n) :
    ∑ s ∈ borlandDennisPinnedᶜ, ‖Ψ s‖ ^ 2 ≤ (n 4 + n 5 - n 3) / (n 2 - n 3) := by
  let paired : Finset (Finset (Fin 6)) :=
    {{0, 1, 2}, {0, 1, 3}, {0, 2, 4}, {0, 3, 4}, {1, 2, 5}, {1, 3, 5}, {2, 4, 5}, {3, 4, 5}}
  have hs {s} (hs : s ∉ paired) : Ψ s = 0 := by
    by_contra h
    exact hs ((by decide : ∀ t : Finset (Fin 6),
      ((0 ∈ t ↔ 5 ∉ t) ∧ (1 ∈ t ↔ 4 ∉ t) ∧ (2 ∈ t ↔ 3 ∉ t)) → t ∈ paired) s
      (borlandDennis_paired_support hΨ hd hn h))
  let w (s : Finset (Fin 6)) := ‖Ψ s‖ ^ 2
  have restrict (f : Finset (Fin 6) → ℝ) :
      ∑ s, f s * w s = ∑ s ∈ paired, f s * w s := by
    exact (Finset.sum_subset (Finset.subset_univ _) fun s _ h => by simp [w, hs h]).symm
  have total : ∑ s ∈ paired, w s = 1 := by
    have hr := restrict (fun _ => 1)
    simp only [one_mul] at hr
    rw [← hr, ← EuclideanSpace.norm_sq_eq, hΨ.1]
    norm_num
  have occ (i : Fin 6) : n i = ∑ s ∈ paired, (if i ∈ s then 1 else 0) * w s := by
    rw [← restrict]
    simpa [w, hd, ite_mul] using rdm1_diag_re Ψ i
  have leak : ∑ s ∈ borlandDennisPinnedᶜ, w s =
      ∑ s ∈ paired, (if s ∉ borlandDennisPinned then 1 else 0) * w s := by
    rw [← restrict]
    simp only [ite_mul, zero_mul, one_mul]
    rw [← Finset.sum_filter, Finset.filter_notMem_eq_sdiff, Finset.compl_eq_univ_sdiff]
  let D := n 4 + n 5 - n 3
  let g := n 2 - n 3
  let a := w {0, 1, 2}
  let b := w {0, 1, 3}
  have hw (s) : 0 ≤ w s := sq_nonneg _
  have gap : 0 < g := sub_pos.mpr (hn (by decide : (2 : Fin 6) < 3))
  have mass : n 2 + n 3 = 1 := by
    rw [occ 2, occ 3]
    simp (config := { decide := true }) [paired] at total ⊢
    linarith
  have tail : n 2 - D ≤ a + b := by
    dsimp only [D, a, b]
    rw [occ 2, occ 3, occ 4, occ 5]
    simp (config := { decide := true }) [paired] at total ⊢
    linarith [hw {2, 4, 5}, hw {3, 4, 5}]
  have outside : ∑ s ∈ borlandDennisPinnedᶜ, w s ≤ D + 2 * b := by
    rw [leak]
    dsimp only [D, b]
    rw [occ 4, occ 5, occ 3]
    simp (config := { decide := true }) [paired, borlandDennisPinned]
    linarith [hw {2, 4, 5}]
  have hdpos : 0 ≤ n 3 := by rw [occ]; positivity
  have coord : n 3 * a + n 2 * b ≤ n 2 * n 3 := middle_weights hd
  have hb : g * b ≤ n 3 * D := by
    dsimp only [g]
    nlinarith only [coord, mul_le_mul_of_nonneg_left tail hdpos]
  apply (le_div_iff₀ gap).mpr
  change (∑ s ∈ borlandDennisPinnedᶜ, w s) * g ≤ D
  calc
    _ ≤ (D + 2 * b) * g := mul_le_mul_of_nonneg_right outside gap.le
    _ ≤ D * (n 2 + n 3) := by dsimp only [g] at *; nlinarith only [hb]
    _ = D := by rw [mass, mul_one]

/-- At exact pinning, every determinant outside 123, 145 and 246 has zero amplitude
in any strictly ordered natural-orbital basis. -/
theorem borlandDennis_pinning {Ψ : Fock 6} (hΨ : IsNState 3 Ψ)
    {n : Fin 6 → ℝ} (hd : rdm1 Ψ = diagonal fun i => (n i : ℂ)) (hn : StrictAnti n)
    (hp : n 4 + n 5 = n 3) {s} (hs : s ∉ borlandDennisPinned) : Ψ s = 0 := by
  have h := borlandDennis_quasipinning hΨ hd hn
  rw [hp, sub_self, zero_div] at h
  have hsing := Finset.single_le_sum (f := fun t => ‖Ψ t‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_compl.mpr hs)
  exact norm_eq_zero.mp (by nlinarith [hsing.trans h, norm_nonneg (Ψ s)])

end QM.ManyBody.Klyachko
