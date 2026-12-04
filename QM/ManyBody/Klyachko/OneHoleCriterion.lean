/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Algebra.MvPolynomial.DominantSchubert
import QM.ManyBody.Klyachko.SlaterTests

/-!
# Klyachko's criterion for one hole

In the sector of N particles in N + 1 orbitals the determinant weights are the
total orbital weight minus the weight of the missing orbital.

## Main results

* `pureFermionCriterion_one_hole` characterizes representability in this sector.
-/

namespace QM.ManyBody.Klyachko

open Equiv.Perm MvPolynomial

private def holeConfig {N : ℕ} (k : Fin (N + 1)) : QM.ManyBody.Conf (N + 1) N :=
  ⟨({k.rev} : Finset _)ᶜ, by simp [Finset.card_compl]⟩

private noncomputable def holeOrder (N : ℕ) : Fin (N + 1) ≃ QM.ManyBody.Conf (N + 1) N :=
  Equiv.ofBijective holeConfig (by
    constructor
    · intro i j h
      simpa [holeConfig] using congrArg (fun c : QM.ManyBody.Conf (N + 1) N => c.valᶜ) h
    · rintro ⟨s, hs⟩
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (show sᶜ.card = 1 by simp [Finset.card_compl, hs])
      exact ⟨i.rev, Subtype.ext (by simpa [holeConfig] using (congrArg (·ᶜ) hi).symm)⟩)

private lemma holeWeight {G : Type*} [AddCommGroup G] {N : ℕ} (k : Fin (N + 1))
    (a : Fin (N + 1) → G) : ∑ i ∈ (holeOrder N k).val, a i = (∑ i, a i) - a k.rev := by
  apply eq_sub_of_add_eq
  change (∑ i ∈ ({k.rev} : Finset _)ᶜ, a i) + a k.rev = _
  simpa only [Finset.sum_singleton] using Finset.sum_compl_add_sum ({k.rev} : Finset _) a

private def reflectPair {d : ℕ} (t : AdjacentPair d) : AdjacentPair d :=
  ⟨(t.val.2.rev, t.val.1.rev), by
    have := t.property
    have := t.val.2.isLt
    simp only [Fin.val_rev]
    omega⟩

private lemma reflect_swap {d : ℕ} (t : AdjacentPair d) (k : Fin d) :
    Equiv.swap (reflectPair t).val.1 (reflectPair t).val.2 k.rev =
      (Equiv.swap t.val.1 t.val.2 k).rev := by
  by_cases hi : k = t.val.1 <;> by_cases hj : k = t.val.2 <;>
    simp_all [reflectPair, Equiv.swap_apply_def]

private lemma reflect_product {d : ℕ} (word : List (AdjacentPair d)) (k : Fin d) :
    (((word.map reflectPair).map fun t => Equiv.swap t.val.1 t.val.2).prod) k.rev =
      (((word.map fun t => Equiv.swap t.val.1 t.val.2).prod) k).rev := by
  induction word with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih, reflect_swap]

private abbrev Poly (d : ℕ) := MvPolynomial (Fin d) ℤ

private noncomputable def holeSubst (d : ℕ) : Poly d →ₐ[ℤ] Poly d :=
  bind₁ fun k => (∑ i : Fin d, X i) - X k.rev

private lemma reflect_difference {d : ℕ} (t : AdjacentPair d) (p : Poly d) :
    adjacentDividedDifference (reflectPair t) (holeSubst d p) =
      holeSubst d (adjacentDividedDifference t p) := by
  let r := reflectPair t
  let s := Equiv.swap t.val.1 t.val.2
  let u := Equiv.swap r.val.1 r.val.2
  have hsum : rename u (∑ i : Fin d, X i : Poly d) = ∑ i, X i := by
    simp only [map_sum, rename_X]
    exact Equiv.sum_comp u _
  have comm : (rename u).comp (holeSubst d) = (holeSubst d).comp (rename s) := by
    apply MvPolynomial.algHom_ext
    intro k
    simp only [AlgHom.comp_apply, holeSubst, bind₁_X_right, rename_X, map_sub, hsum]
    rw [show u k.rev = (s k).rev from reflect_swap t k]
  have delta : holeSubst d (X t.val.1 - X t.val.2) = X r.val.1 - X r.val.2 := by
    simp only [map_sub, holeSubst, bind₁_X_right, r, reflectPair]
    ring
  have hne : r.val.1 ≠ r.val.2 := by
    intro h
    have := r.property
    rw [h] at this
    omega
  apply mul_right_cancel₀ (sub_ne_zero.mpr ((X_injective (R := ℤ)).ne hne))
  change adjacentDividedDifference r _ * _ = _
  rw [adjacentDividedDifference_mul_sub, ← delta, ← map_mul, adjacentDividedDifference_mul_sub,
    map_sub]
  exact congrArg (holeSubst d p - ·) (DFunLike.congr_fun comm p)

private lemma reflect_word {d : ℕ} (word : List (AdjacentPair d)) (p : Poly d) :
    (word.map reflectPair).foldr adjacentDividedDifference (holeSubst d p) =
      holeSubst d (word.foldr adjacentDividedDifference p) := by
  induction word with
  | nil => rfl
  | cons t ts ih => simp only [List.map_cons, List.foldr_cons, ih, reflect_difference]

private lemma hole_test {N : ℕ} (n : Fin (N + 1) → ℝ)
    (test : SatisfiesKlyachko (Nat.le_succ N) n) :
    ∑ i, (i.val : ℝ) * n i ≤ (∑ i : Fin (N + 1), (i.val : ℝ)) - N := by
  dsimp only [SatisfiesKlyachko, SatisfiesKlyachkoAt] at test
  generalize_proofs hpos at test
  generalize h : (N + 1).choose N = D at hpos test
  have he : D = N + 1 := h.symm.trans (Nat.choose_succ_self_right N)
  clear h
  subst D
  let a (i : Fin (N + 1)) : ℝ := i.rev.val
  have ha : StrictAnti a := fun _ _ h => Nat.cast_lt.mpr (Fin.rev_lt_rev.mpr h)
  have ho : StrictAnti (fun k => ∑ i ∈ (holeOrder N k).val, a i) := by
    intro i j hij
    simp only [holeWeight, a, Fin.rev_rev]
    exact sub_lt_sub_left (Nat.cast_lt.mpr hij) _
  obtain ⟨word, hr, htop⟩ := exists_reducedWord_column (0 : Fin (N + 1))
  simp only [Fin.cycleRange_zero, inv_one, one_mul] at hr
  have hv : IsReducedWord (word.map reflectPair) Fin.revPerm := by
    refine ⟨?_, by simpa using hr.2⟩
    apply Equiv.ext
    intro i
    simpa [hr.1] using reflect_product word i.rev
  have hw : IsReducedWord [] ((Fin.revPerm : Equiv.Perm (Fin (N + 1)))⁻¹ * Fin.revPerm) := by
    have none (p : Fin (N + 1) × Fin (N + 1)) : ¬ (p.1 < p.2 ∧ p.2 < p.1) := fun h => h.1.asymm h.2
    simp [IsReducedWord, inversionCount, none]
  have hc : schubertCoefficient (holeOrder N) (word.map reflectPair) [] ≠ 0 := by
    simp only [schubertCoefficient, List.foldr_nil, holeWeight]
    change constantCoeff
      ((word.map reflectPair).foldr adjacentDividedDifference (holeSubst _ _)) ≠ 0
    rw [reflect_word, htop]
    have hI : Finset.Iio (0 : Fin (N + 1)) = ∅ := by ext; simp
    simp [hI]
  have H := test a ha _ ho Fin.revPerm Fin.revPerm rfl _ [] hv hw hc
  rw [← Equiv.sum_comp Fin.revPerm (fun i => a i * n (Fin.revPerm i))] at H
  change (∑ i : Fin (N + 1), (i.rev.rev.val : ℝ) * n i.rev.rev) ≤
    ∑ i ∈ (holeOrder N (0 : Fin (N + 1)).rev).val, a i at H
  have total : ∑ i, a i = ∑ i : Fin (N + 1), (i.val : ℝ) :=
    Equiv.sum_comp Fin.revPerm (fun i : Fin (N + 1) => (i.val : ℝ))
  simpa only [Fin.rev_rev, holeWeight, total, a, Fin.rev_zero, Fin.val_last] using H

/-- With one hole, the generalized Pauli tests are equivalent to pure representability.
The first N occupations are one and the final occupation is zero. -/
theorem pureFermionCriterion_one_hole {N : ℕ} (n : Fin (N + 1) → ℝ)
    (hn : Antitone n) (hb : ∀ i, n i ∈ Set.Icc (0 : ℝ) 1) (hs : ∑ i, n i = N) :
    (∃ Ψ : Fock (N + 1), IsNState N Ψ ∧ rdm1 Ψ = Matrix.diagonal fun i => (n i : ℂ)) ↔
      SatisfiesKlyachko (Nat.le_succ N) n := by
  have spectrum (hfilled : ∀ j : Fin N, n j.castSucc = 1) :
      n = fun i => if i.val < N then 1 else 0 := by
    have hlast := hs
    rw [Fin.sum_univ_castSucc] at hlast
    simp only [hfilled, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at hlast
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using (show n (Fin.last N) = 0 by linarith)
    · simpa [j.isLt] using hfilled j
  constructor
  · rintro ⟨Ψ, hΨ, hd⟩
    have bound := occupation_le_sum_compl hΨ hd Finset.univ (by simp)
      (fun i _ => hn (Fin.le_last i))
    have hz : n (Fin.last N) = 0 := le_antisymm (by simpa using bound) (hb _).1
    have hs' := hs
    rw [Fin.sum_univ_castSucc, hz, add_zero] at hs'
    have hsum : ∑ j : Fin N, (1 - n j.castSucc) = 0 := by simp [Finset.sum_sub_distrib, hs']
    have hp := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => sub_nonneg.mpr (hb (Fin.castSucc j)).2)).mp hsum
    rw [spectrum (fun j => (sub_eq_zero.mp (hp j (Finset.mem_univ _))).symm)]
    exact satisfiesKlyachko_slater _
  · intro test
    have H := hole_test n test
    have mass : ∑ i, (1 - n i) = 1 := by simp [Finset.sum_sub_distrib, hs]
    have hsum : ∑ i : Fin (N + 1), ((N : ℝ) - i.val) * (1 - n i) ≤ 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, mass, mul_one]
      simpa only [mul_sub, mul_one, Finset.sum_sub_distrib] using
        (show (N : ℝ) - ((∑ i : Fin (N + 1), (i.val : ℝ)) - ∑ i, (i.val : ℝ) * n i) ≤ 0 by linarith)
    have hnn (i : Fin (N + 1)) : 0 ≤ ((N : ℝ) - i.val) * (1 - n i) :=
      mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)))
        (sub_nonneg.mpr (hb i).2)
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).mp
      (le_antisymm hsum (Finset.sum_nonneg fun j _ => hnn j))
    have hp (j : Fin N) : n j.castSucc = 1 := by
      have h := mul_eq_zero.mp (he j.castSucc (Finset.mem_univ _))
      exact (sub_eq_zero.mp (h.resolve_left
        (sub_ne_zero.mpr (ne_of_gt (Nat.cast_lt.mpr j.isLt))))).symm
    let s := orbitalPrefix (N + 1) N
    refine ⟨EuclideanSpace.single s 1, ?_, ?_⟩
    · simpa only [s, card_orbitalPrefix (Nat.le_succ N)] using isNState_single s
    · rw [rdm1_single, spectrum hp]
      congr 1
      funext i
      by_cases hi : i.val < N <;> simp [s, orbitalPrefix, hi]

end QM.ManyBody.Klyachko
