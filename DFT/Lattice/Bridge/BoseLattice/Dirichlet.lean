/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Lattice.Bridge.BoseLattice.Grid

/-!
# Periodic grid quadratic form and point evaluation

## Main results

* `grid_form` computes the expectation of the discrete scalar Hamiltonian.
* `point_bound` estimates one value by the mass and the discrete kinetic energy.
-/

namespace DFT.Lattice.Bridge.BoseLattice

open Matrix Matrix.Spectral Real QM.ManyBody.BoseMode
open scoped ComplexOrder
noncomputable section

variable {M : ℕ} [NeZero M] {β : ℝ} {v : Fin M → ℝ}

lemma grid_action (v : Fin M → ℝ) (z : Fin M → ℂ) (i : Fin M) :
    (field (kinetic M) v *ᵥ z) i =
      (M : ℂ) ^ 2 * (z i - z (i + 1)) + (M : ℂ) ^ 2 * (z i - z (i - 1)) +
        v i * z i := by
  simp [mulVec, dotProduct, field, kinetic, diagonal_apply, add_mul, sub_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul]
  ring

/-- Kinetic form on site amplitudes in the counting measure normalization. -/
def gridK (z : Fin M → ℂ) := (M : ℝ) ^ 2 * ∑ i, ‖z (i + 1) - z i‖ ^ 2

lemma grid_form (v : Fin M → ℝ) (z : Fin M → ℂ) :
    (star z ⬝ᵥ (field (kinetic M) v *ᵥ z)).re =
      gridK z + ∑ i, v i * ‖z i‖ ^ 2 := by
  let h (i j : Fin M) := (star (z i) * ((M : ℂ) ^ 2 * (z i - z j))).re
  have shift : ∑ i, h i (i - 1) = ∑ i, h (i + 1) i := by
    simpa using (Equiv.sum_comp (Equiv.addRight (1 : Fin M)) (fun i ↦ h i (i - 1))).symm
  have H (i : Fin M) : h i (i + 1) + h (i + 1) i = (M : ℝ) ^ 2 * ‖z (i + 1) - z i‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [h, pow_two]
    ring
  have diag (i : Fin M) : (star (z i) * (v i * z i : ℂ)).re = v i * ‖z i‖ ^ 2 := by
    simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, grid_action, mul_add, Complex.add_re,
    Finset.sum_add_distrib, diag]
  congr 1
  change (∑ i, h i (i + 1)) + (∑ i, h i (i - 1)) = _
  rw [shift, ← Finset.sum_add_distrib, gridK, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ H i

lemma grid_path (z : Fin M → ℂ) (i j : Fin M) :
    ‖z i - z j‖ ≤ ∑ k, ‖z (k + 1) - z k‖ := by
  let g (n : ℕ) := z (j + Fin.ofNat M n)
  have he : g (i - j).val = z i := by simp [g]
  calc
    _ = ‖∑ k ∈ Finset.range (i - j).val, (g (k + 1) - g k)‖ := by
      rw [Finset.sum_range_sub, he, show g 0 = z j by simp [g]]
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range M, ‖g (k + 1) - g k‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (i - j).isLt.le)
        (fun _ _ _ ↦ norm_nonneg _)
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp (Equiv.addLeft j)
        (fun k ↦ ‖z (k + 1) - z k‖)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [g, ← Fin.add_ofNat, Fin.ofNat_val_eq_self, Equiv.coe_addLeft, add_assoc]
      rfl

lemma point_bound (z : Fin M → ℂ) (i : Fin M) {a : ℝ} (ha : 0 ≤ a) :
    a * (z i).re ≤ (∑ j, ‖z j‖ ^ 2) + gridK z + a ^ 2 / (2 * M) := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  let D (j : Fin M) := ‖z (j + 1) - z j‖
  have step (j : Fin M) :
      a * (z i).re ≤ a * ‖z j‖ + a * ∑ k, D k := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans ?_) ha
    linarith [grid_path z i j, norm_sub_norm_le (z i) (z j),
      show ∑ k, D k = ∑ k, ‖z (k + 1) - z k‖ from rfl]
  have low := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ step j
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.mul_sum] at low
  have high (j : Fin M) : a * ‖z j‖ + M * (a * D j) ≤
      M * ‖z j‖ ^ 2 + M * (M ^ 2 * D j ^ 2) + a ^ 2 / (2 * M) := by
    field_simp
    nlinarith [sq_nonneg (2 * M * ‖z j‖ - a), sq_nonneg (2 * (M : ℝ)^2 * D j - a)]
  apply le_of_mul_le_mul_left _ hm
  refine low.trans ?_
  rw [← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum fun j _ ↦ high j).trans_eq ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, gridK, D]
  ring

end

end DFT.Lattice.Bridge.BoseLattice
