/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import ForMathlib.Analysis.SpecialFunctions.LondonKernel

/-!
# Pairwise London dispersion between parallel wires and sheets

Two bodies interact through the pairwise London potential `w(r) = -C₆ / r⁶` between points of
`ℝ³`. Wire 1 is the line `{(x, 0, 0)}` and wire 2 the parallel line `{(x, D, 0)}`, with uniform
linear densities `λ₁`, `λ₂`. Sheet 1 is the plane `{(x, y, 0)}` and sheet 2 the plane
`{(x, y, D)}`, with uniform areal densities `σ₁`, `σ₂`.

The energy per length is `λ₁ λ₂` times the potential of one point of wire 1 integrated over
wire 2. The energy per area is defined the same way for the sheets. The point of the first body
does not matter (`wireEnergyPerLength_eq_base`, `sheetEnergyPerArea_eq_base`).

## Main results

* `wireEnergyPerLength_eq`: `E/L = -(3π/8) C₆ λ₁ λ₂ / D⁵`, the insulating-wire row of M7.
* `sheetEnergyPerArea_eq`: `E/A = -(π/2) C₆ σ₁ σ₂ / D⁴`, the insulating-sheet row of M7.

Both are the integrals of `LondonKernel` times the prefactor `-C₆` and the densities.
-/

open Real MeasureTheory

namespace QM.Dispersion

/-- The pairwise London potential `w(r) = -C₆ / r⁶`. -/
noncomputable def londonPotential (C6 r : ℝ) : ℝ := -C6 / r ^ 6

/-- The point `(x, y, z)` of `ℝ³`. -/
noncomputable def pt (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x, y, z]

lemma dist_pt (x y z x' y' z' : ℝ) :
    dist (pt x y z) (pt x' y' z') = √((x - x') ^ 2 + (y - y') ^ 2 + (z - z') ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [pt, Fin.sum_univ_three, Real.dist_eq, sq_abs, add_assoc]

lemma londonPotential_dist_pt (C6 x y z x' y' z' : ℝ) :
    londonPotential C6 (dist (pt x y z) (pt x' y' z')) =
      -C6 * (((x - x') ^ 2 + (y - y') ^ 2 + (z - z') ^ 2) ^ 3)⁻¹ := by
  rw [londonPotential, dist_pt, div_eq_mul_inv]
  congr 2
  rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, Real.sq_sqrt (by positivity)]

/-- **Energy per length** of two parallel wires at separation `D` with linear densities ``lam₁`,
`lam₂`: the London potential of the point `(0, 0, 0)` of wire 1, integrated over wire 2. -/
noncomputable def wireEnergyPerLength (C6 lam₁ lam₂ D : ℝ) : ℝ :=
  lam₁ * lam₂ * ∫ x : ℝ, londonPotential C6 (dist (pt 0 0 0) (pt x D 0))

/-- **Energy per area** of two parallel sheets at separation `D` with areal densities `σ₁`, `σ₂`:
the London potential of the point `(0, 0, 0)` of sheet 1, integrated over sheet 2. -/
noncomputable def sheetEnergyPerArea (C6 σ₁ σ₂ D : ℝ) : ℝ :=
  σ₁ * σ₂ * ∫ p : ℝ × ℝ, londonPotential C6 (dist (pt 0 0 0) (pt p.1 p.2 D))

/-- The wire energy does not depend on the base point `(x₀, 0, 0)` of wire 1. -/
theorem wireEnergyPerLength_eq_base (C6 lam₁ lam₂ D x₀ : ℝ) :
    wireEnergyPerLength C6 lam₁ lam₂ D =
      lam₁ * lam₂ * ∫ x : ℝ, londonPotential C6 (dist (pt x₀ 0 0) (pt x D 0)) := by
  unfold wireEnergyPerLength
  congr 1
  simp only [londonPotential_dist_pt]
  rw [← integral_sub_right_eq_self (fun x => -C6 * (((x₀ - x) ^ 2 + (0 - D) ^ 2 + (0 - 0) ^ 2) ^ 3)⁻¹)
    (-x₀)]
  congr 1
  funext x
  ring_nf

/-- The sheet energy does not depend on the base point `(x₀, y₀, 0)` of sheet 1. -/
theorem sheetEnergyPerArea_eq_base (C6 σ₁ σ₂ D x₀ y₀ : ℝ) :
    sheetEnergyPerArea C6 σ₁ σ₂ D =
      σ₁ * σ₂ * ∫ p : ℝ × ℝ, londonPotential C6 (dist (pt x₀ y₀ 0) (pt p.1 p.2 D)) := by
  unfold sheetEnergyPerArea
  congr 1
  simp only [londonPotential_dist_pt]
  rw [← integral_sub_right_eq_self
    (fun p : ℝ × ℝ => -C6 * (((x₀ - p.1) ^ 2 + (y₀ - p.2) ^ 2 + (0 - D) ^ 2) ^ 3)⁻¹) (-(x₀, y₀))]
  congr 1
  funext p
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]
  ring_nf

/-- **Insulating wires: the `D⁻⁵` law.** -/
theorem wireEnergyPerLength_eq (C6 lam₁ lam₂ : ℝ) {D : ℝ} (hD : 0 < D) :
    wireEnergyPerLength C6 lam₁ lam₂ D = -(3 * π / 8) * C6 * lam₁ * lam₂ / D ^ 5 := by
  unfold wireEnergyPerLength
  simp only [londonPotential_dist_pt]
  have h : ∀ x : ℝ, -C6 * (((0 - x) ^ 2 + (0 - D) ^ 2 + (0 - 0) ^ 2) ^ 3)⁻¹ =
      -C6 * ((x ^ 2 + D ^ 2) ^ 3)⁻¹ := fun x => by ring_nf
  simp only [h, integral_const_mul, LondonKernel.integral_inv_sq_add_sq_pow_three hD]
  field_simp

/-- **Insulating sheets: the `D⁻⁴` law.** -/
theorem sheetEnergyPerArea_eq (C6 σ₁ σ₂ : ℝ) {D : ℝ} (hD : 0 < D) :
    sheetEnergyPerArea C6 σ₁ σ₂ D = -(π / 2) * C6 * σ₁ * σ₂ / D ^ 4 := by
  unfold sheetEnergyPerArea
  simp only [londonPotential_dist_pt]
  have h : ∀ p : ℝ × ℝ, -C6 * (((0 - p.1) ^ 2 + (0 - p.2) ^ 2 + (0 - D) ^ 2) ^ 3)⁻¹ =
      -C6 * ((p.1 ^ 2 + p.2 ^ 2 + D ^ 2) ^ 3)⁻¹ := fun p => by ring_nf
  simp only [h, integral_const_mul, LondonKernel.integral_inv_sq_add_sq_add_sq_pow_three hD]
  field_simp

end QM.Dispersion
