/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Finite.Matsubara

/-!
# Recovering residues from finite Matsubara data

## Main results

* `norm_residue_sub_recovery_le` bounds each residue error by the sum of the sample
  tolerances weighted by absolute entries of the explicit inverse sampling matrix.
* `residues_eq_of_imaginary_samples`: for a scalar pole expansion with known distinct
  real poles, one distinct nonzero imaginary frequency per pole determines all residues.
* `residues_eq_of_fermionFreq_samples` specializes this to any choice of distinct
  fermionic Matsubara indices at positive inverse temperature.
-/

namespace QM.Green

open Complex Finset Polynomial Lagrange QM.Finite

/-- Entry of the inverse sampling matrix, evaluated using Lagrange interpolation. -/
noncomputable def residueSampleWeight {n : ℕ} (p ω : Fin n → ℝ) (j a : Fin n) : ℂ :=
  let pole (k : Fin n) : ℂ := p k
  let z (b : Fin n) : ℂ := I * ω b
  (nodal univ pole).eval (z a) * (Lagrange.basis univ z a).eval (pole j) /
    (nodal (univ.erase j) pole).eval (pole j)

private theorem recover_residue {n : ℕ} {p ω : Fin n → ℝ} (r : Fin n → ℂ)
    (hp : Function.Injective p) (hω : Function.Injective ω) (hnz : ∀ a, ω a ≠ 0)
    (j : Fin n) :
    r j = ∑ a, residueSampleWeight p ω j a * ∑ k, r k / (I * ω a - p k) := by
  classical
  let pole (k : Fin n) : ℂ := p k
  let z (a : Fin n) : ℂ := I * ω a
  let g (a : Fin n) := ∑ k, r k / (z a - pole k)
  let P : ℂ[X] := ∑ k, C (r k) * nodal (univ.erase k) pole
  have hz : Function.Injective z := by
    intro a b hab
    exact hω (by simpa [z] using congrArg Complex.im hab)
  have hoff (a k) : z a ≠ pole k := by
    intro h
    exact hnz a (by simpa [z, pole] using congrArg Complex.im h)
  have hdeg : P.degree < (univ : Finset (Fin n)).card := by
    apply (degree_sum_le _ _).trans_lt
    apply (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2
    intro k hk
    by_cases h : r k = 0
    · simp [h]
    · rw [degree_C_mul h, degree_nodal]
      exact_mod_cast card_erase_lt_of_mem hk
  have hval (a) : P.eval (z a) = g a * (nodal univ pole).eval (z a) := by
    simp only [P, eval_finsetSum, eval_mul, eval_C, g, sum_mul]
    apply sum_congr rfl
    intro k _
    rw [nodal_eq_mul_nodal_erase (mem_univ k), eval_mul, eval_sub, eval_X, eval_C]
    field_simp [sub_ne_zero.mpr (hoff a k)]
  let d := (nodal (univ.erase j) pole).eval (pole j)
  have hd : d ≠ 0 := by
    apply eval_nodal_not_at_node
    intro k hk h
    exact (ne_of_mem_erase hk) (hp (by simpa [pole] using h)).symm
  have hpole : P.eval (pole j) = r j * d := by
    simp only [P, eval_finsetSum, eval_mul, eval_C]
    apply sum_eq_single j
    · intro k _ hkj
      rw [eval_nodal_at_node (mem_erase.mpr ⟨hkj.symm, mem_univ j⟩), mul_zero]
    · simp
  have h := congrArg (eval (pole j)) (eq_interpolate hz.injOn hdeg)
  simp only [hpole, interpolate_apply, eval_finsetSum, eval_mul, eval_C, hval] at h
  change r j = ∑ a, residueSampleWeight p ω j a * g a
  calc
    r j = (r j * d) / d := by field_simp
    _ = _ := by
      rw [h, sum_div]
      apply sum_congr rfl
      intro a _
      dsimp only [residueSampleWeight, d, z, pole, g]
      ring

/-- Componentwise recovery error on fixed distinct poles, allowing a different
complex sample error tolerance at each distinct nonzero imaginary frequency. -/
theorem norm_residue_sub_recovery_le {n : ℕ} {p ω : Fin n → ℝ} {r y : Fin n → ℂ}
    {ε : Fin n → ℝ} (hp : Function.Injective p) (hω : Function.Injective ω)
    (hnz : ∀ a, ω a ≠ 0)
    (herr : ∀ a, ‖y a - ∑ k, r k / (I * ω a - p k)‖ ≤ ε a) (j : Fin n) :
    ‖r j - ∑ a, residueSampleWeight p ω j a * y a‖ ≤
      ∑ a, ‖residueSampleWeight p ω j a‖ * ε a := by
  let g (a : Fin n) := ∑ k, r k / (I * ω a - p k)
  let b := residueSampleWeight p ω j
  calc
    _ = ‖∑ a, b a * (g a - y a)‖ := by
      simp only [mul_sub, sum_sub_distrib]
      rw [← recover_residue r hp hω hnz j]
    _ ≤ ∑ a, ‖b a * (g a - y a)‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply sum_le_sum
      intro a _
      rw [norm_mul, norm_sub_rev]
      exact mul_le_mul_of_nonneg_left (herr a) (norm_nonneg _)

/-- Two scalar expansions on the same distinct real poles have identical residues
if their values agree at as many distinct nonzero imaginary frequencies as poles. -/
theorem residues_eq_of_imaginary_samples {n : ℕ} {p ω : Fin n → ℝ} {r s : Fin n → ℂ}
    (hp : Function.Injective p) (hω : Function.Injective ω) (hnz : ∀ a, ω a ≠ 0)
    (hsample : ∀ a, ∑ j, r j / (I * ω a - p j) = ∑ j, s j / (I * ω a - p j)) :
    r = s := by
  funext j
  exact (recover_residue r hp hω hnz j).trans (by
    simp_rw [hsample]
    exact (recover_residue s hp hω hnz j).symm)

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
