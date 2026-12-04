/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Finite.Matsubara

/-!
# Recovering residues from finite Matsubara data

## Main results

* `residues_eq_of_imaginary_samples`: for a scalar pole expansion with known distinct
  real poles, one distinct nonzero imaginary frequency per pole determines all residues.
* `residues_eq_of_fermionFreq_samples` specializes this to any choice of distinct
  fermionic Matsubara indices at positive inverse temperature.
-/

namespace QM.Green

open Complex Finset Polynomial Lagrange QM.Finite

/-- Two scalar expansions on the same distinct real poles have identical residues
if their values agree at as many distinct nonzero imaginary frequencies as poles. -/
theorem residues_eq_of_imaginary_samples {n : ℕ} {p ω : Fin n → ℝ} {r s : Fin n → ℂ}
    (hp : Function.Injective p) (hω : Function.Injective ω) (hnz : ∀ a, ω a ≠ 0)
    (hsample : ∀ a, ∑ j, r j / (I * ω a - p j) = ∑ j, s j / (I * ω a - p j)) :
    r = s := by
  classical
  let pole (j : Fin n) : ℂ := p j
  let z (a : Fin n) : ℂ := I * ω a
  have hz : Function.Injective z := by
    intro a b hab
    exact hω (by simpa [z] using congrArg Complex.im hab)
  have hoff (a j) : z a ≠ pole j := by
    intro h
    exact hnz a (by simpa [z, pole] using congrArg Complex.im h)
  -- Clear the common denominator, leaving a sum of products with one factor removed.
  let P : ℂ[X] := ∑ j, C (r j - s j) * nodal (univ.erase j) pole
  have hP : P = 0 := by
    apply eq_zero_of_degree_lt_of_eval_index_eq_zero univ hz.injOn
    · apply (degree_sum_le _ _).trans_lt
      apply (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2
      intro j hj
      by_cases h : r j - s j = 0
      · simp [h]
      · rw [degree_C_mul h, degree_nodal]
        exact_mod_cast card_erase_lt_of_mem hj
    · intro a _
      have hsum : ∑ j, (r j - s j) / (z a - pole j) = 0 := by
        simpa only [sub_div, sum_sub_distrib, sub_eq_zero, z, pole] using hsample a
      calc
        P.eval (z a) = ∑ j, (r j - s j) * (nodal (univ.erase j) pole).eval (z a) := by
          simp [P, eval_finsetSum]
        _ = ∑ j, (r j - s j) / (z a - pole j) * (nodal univ pole).eval (z a) := by
          apply sum_congr rfl
          intro j _
          rw [nodal_eq_mul_nodal_erase (mem_univ j), eval_mul, eval_sub, eval_X, eval_C]
          field_simp [sub_ne_zero.mpr (hoff a j)]
        _ = 0 := by rw [← sum_mul, hsum, zero_mul]
  -- At a pole only the term belonging to that pole survives.
  funext j
  have heval := congrArg (eval (pole j)) hP
  simp only [P, eval_finsetSum, eval_mul, eval_C, eval_zero] at heval
  rw [sum_eq_single j] at heval
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp heval).resolve_right
    apply eval_nodal_not_at_node
    intro l hl h
    exact (ne_of_mem_erase hl) (hp (by simpa [pole] using h)).symm
  · intro l _ hlj
    rw [eval_nodal_at_node (mem_erase.mpr ⟨hlj.symm, mem_univ j⟩), mul_zero]
  · simp

/-- Any distinct fermionic Matsubara indices at positive inverse temperature
give enough samples to determine the residues of a known-pole scalar expansion. -/
theorem residues_eq_of_fermionFreq_samples {n : ℕ} {β : ℝ} (hβ : 0 < β)
    {p : Fin n → ℝ} {m : Fin n → ℤ} {r s : Fin n → ℂ}
    (hp : Function.Injective p) (hm : Function.Injective m)
    (hsample : ∀ a, ∑ j, r j / (I * fermionFreq β (m a) - p j) =
      ∑ j, s j / (I * fermionFreq β (m a) - p j)) : r = s := by
  apply residues_eq_of_imaginary_samples hp _ (fun a ↦ fermionFreq_ne_zero hβ.ne' (m a)) hsample
  intro a b hab
  apply hm
  change fermionFreq β (m a) = fermionFreq β (m b) at hab
  simp only [fermionFreq, div_left_inj₀ hβ.ne', mul_left_inj' Real.pi_ne_zero,
    add_left_inj, mul_right_inj' (by norm_num : (2 : ℝ) ≠ 0)] at hab
  exact_mod_cast hab

end QM.Green
