/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Algebra.MvPolynomial.DominantSchubert
import QM.ManyBody.Klyachko.SlaterTests

/-!
# Klyachko's criterion for one fermion

Reversing both orderings selects a single test whose determinant weight is zero.
The resulting inequality forces every occupation after the first to vanish.

## Main results

* `pureFermionCriterion_one_fermion` gives both directions for every positive orbital count.
-/

namespace QM.ManyBody.Klyachko

open Equiv.Perm MvPolynomial

private def singletonConfig {d : ℕ} (i : Fin d) : QM.ManyBody.Conf d 1 := ⟨{i}, by simp⟩

private noncomputable def singletonOrder (d : ℕ) : Fin d ≃ QM.ManyBody.Conf d 1 :=
  Equiv.ofBijective singletonConfig (by
    constructor
    · intro i j h
      simpa [singletonConfig] using congrArg Subtype.val h
    · rintro ⟨s, hs⟩
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hs
      exact ⟨i, rfl⟩)

private lemma singletonOrder_val {d : ℕ} (i : Fin d) : (singletonOrder d i).val = {i} := rfl

-- At filling one the determinant ordering has the same dimension as the orbital ordering.
private lemma reversed_test {d : ℕ} (hNd : 1 ≤ d) (n : Fin d → ℝ)
    (test : SatisfiesKlyachko hNd n) : ∑ i, (i.val : ℝ) * n i ≤ 0 := by
  dsimp only [SatisfiesKlyachko, SatisfiesKlyachkoAt] at test
  generalize_proofs hpos at test
  generalize h : d.choose 1 = D at hpos test
  have he : D = d := h.symm.trans (Nat.choose_one_right d)
  clear h
  subst D
  let : NeZero d := ⟨hpos.ne'⟩
  let a (i : Fin d) : ℝ := i.rev.val
  have ha : StrictAnti a := fun _ _ h => Nat.cast_lt.mpr (Fin.rev_lt_rev.mpr h)
  have ho : StrictAnti (fun k => ∑ i ∈ (singletonOrder d k).val, a i) := by
    simpa only [singletonOrder_val, Finset.sum_singleton] using ha
  obtain ⟨vw, hv, htop⟩ := exists_reducedWord_column (0 : Fin d)
  simp only [Fin.cycleRange_zero, inv_one, one_mul] at hv
  have hw : IsReducedWord [] ((Fin.revPerm : Equiv.Perm (Fin d))⁻¹ * Fin.revPerm) := by
    have none (p : Fin d × Fin d) : ¬ (p.1 < p.2 ∧ p.2 < p.1) := fun h => h.1.asymm h.2
    simp [IsReducedWord, inversionCount, none]
  have hc : schubertCoefficient (singletonOrder d) vw [] ≠ 0 := by
    simp only [schubertCoefficient, List.foldr_nil, map_prod, map_pow, bind₁_X_right,
      singletonOrder_val, Finset.sum_singleton, htop]
    have hI : Finset.Iio (0 : Fin d) = ∅ := by ext; simp
    simp [hI]
  have H := test a ha _ ho Fin.revPerm Fin.revPerm rfl vw [] hv hw hc
  rw [← Equiv.sum_comp Fin.revPerm (fun i => a i * n (Fin.revPerm i))] at H
  change (∑ i : Fin d, (i.rev.rev.val : ℝ) * n i.rev.rev) ≤
    ∑ i ∈ (singletonOrder d (0 : Fin d).rev).val, (i.rev.val : ℝ) at H
  simpa only [singletonOrder_val, Finset.sum_singleton, Fin.rev_rev, Fin.val_zero,
    Nat.cast_zero] using H

/-- At filling one the generalized Pauli tests characterize pure representability
in every orbital dimension. -/
theorem pureFermionCriterion_one_fermion {d : ℕ} (hNd : 1 ≤ d) (n : Fin d → ℝ)
    (hn : Antitone n) (hpos : ∀ i, 0 ≤ n i) (hs : ∑ i, n i = 1) :
    (∃ Ψ : Fock d, IsNState 1 Ψ ∧ rdm1 Ψ = Matrix.diagonal fun i => (n i : ℂ)) ↔
      SatisfiesKlyachko hNd n := by
  let : NeZero d := ⟨by omega⟩
  have spectrum (hz : ∀ i : Fin d, i ≠ 0 → n i = 0) :
      n = fun i => if i.val < 1 then 1 else 0 := by
    have hsum : ∑ i, n i = n 0 :=
      Finset.sum_eq_single 0 (fun j _ hj => hz j hj) (by simp)
    funext i
    by_cases h : i = 0
    · subst i; simpa using hsum.symm.trans hs
    · have hval : ¬ i.val < 1 := by
        intro H
        exact h (Fin.ext (by change i.val = 0; omega))
      simp [hval, hz i h]
  constructor
  · rintro ⟨Ψ, hΨ, hd⟩
    rw [spectrum (fun i hi => ?_)]
    · exact satisfiesKlyachko_slater hNd
    · have H := min_occupation_le_sum_holes hΨ hd ∅ (by simp)
          (i := 0) (j := i) (by simp) (by simp) hi.symm
      exact le_antisymm (by simpa [min_eq_right (hn (Fin.zero_le i))] using H) (hpos i)
  · intro hk
    have H := reversed_test hNd n hk
    have hz : ∀ i, (i.val : ℝ) * n i = 0 :=
      fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg
        (Nat.cast_nonneg j.val) (hpos j))).mp
          (le_antisymm H (Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hpos j))) i
          (Finset.mem_univ _)
    have he := spectrum (fun i hi => (mul_eq_zero.mp (hz i)).resolve_left (by
      intro h; exact hi (Fin.ext (by change i.val = 0; exact_mod_cast h))))
    refine ⟨EuclideanSpace.single {(0 : Fin d)} 1, by simpa using isNState_single {(0 : Fin d)}, ?_⟩
    rw [rdm1_single, he]
    congr 1
    funext i
    by_cases h : i = 0
    · simp [h]
    · have hval : ¬ i.val < 1 := fun H => h (Fin.ext (by change i.val = 0; omega))
      simp [h, hval]

end QM.ManyBody.Klyachko
