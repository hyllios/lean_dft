/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Cartesian derivatives of radial orbitals

## Main results

* `D_norm` and `D_radial` compute the first and diagonal second derivatives
  of the radius away from a nucleus.
* `radial_lp` bounds multiplication by a unit radial component.
-/

namespace QM.Schrodinger.Basis

open MeasureTheory Filter
noncomputable section

variable {d : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

/-- Coordinate derivative along the orthonormal basis. -/
def D (i : Fin d) (f : X → ℝ) (x : X) :=
  fderiv ℝ f x (EuclideanSpace.basisFun (Fin d) ℝ i)

lemma continuous_D (hf : ContDiff ℝ 1 f) (i : Fin d) : Continuous (D i f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- Cartesian component of the unit radial vector, extended by zero. -/
def radial (i : Fin d) (x : X) := x i / ‖x‖

variable {x : EuclideanSpace ℝ (Fin d)} {f : EuclideanSpace ℝ (Fin d) → ℝ}

lemma norm_diff (hx : x ≠ 0) : DifferentiableAt ℝ (fun y : X => ‖y‖) x :=
  differentiableAt_id.norm ℝ hx

lemma D_norm (hx : x ≠ 0) (i : Fin d) :
    D i (fun y => ‖y‖) x = radial i x := by
  have he : D i (fun y => ‖y‖ ^ 2) x = 2 * x i := by
    simp [D, EuclideanSpace.inner_single_right]
  simp only [D, sq, fderiv_fun_mul (norm_diff hx) (norm_diff hx),
    add_apply, smul_apply, smul_eq_mul] at he
  rw [radial, eq_div_iff (norm_ne_zero_iff.mpr hx)]
  unfold D
  linarith

lemma radial_diff (hx : x ≠ 0) (i : Fin d) : DifferentiableAt ℝ (radial i) x := by
  unfold radial
  simp only [div_eq_mul_inv]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).differentiableAt.mul
    ((norm_diff hx).fun_inv (norm_ne_zero_iff.mpr hx))

lemma D_radial (hx : x ≠ 0) (i : Fin d) :
    D i (radial i) x = (1 - radial i x ^ 2) / ‖x‖ := by
  let L : X →L[ℝ] ℝ := EuclideanSpace.proj i
  have he : (fun y => radial i y * ‖y‖) = L := by
    funext y
    by_cases h : y = 0
    · simp [h]
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)
  have he' : D i (fun y => radial i y * ‖y‖) x = 1 := by
    rw [he, D, L.hasFDerivAt.fderiv]
    simp [L]
  rw [D, fderiv_fun_mul (radial_diff hx i) (norm_diff hx), add_apply, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul] at he'
  change radial i x * D i (fun y => ‖y‖) x + ‖x‖ * D i (radial i) x = 1 at he'
  rw [D_norm hx] at he'
  rw [eq_div_iff (norm_ne_zero_iff.mpr hx)]
  linarith

lemma radial_bound (i : Fin d) (x : X) : |radial i x| ≤ 1 := by
  by_cases hx : x = 0
  · simp [radial, hx]
  rw [radial, abs_div, abs_norm, div_le_one (norm_pos_iff.mpr hx), ← Real.norm_eq_abs]
  exact PiLp.norm_apply_le _ _

lemma radial_sum (hx : x ≠ 0) : ∑ i, radial i x ^ 2 = 1 := by
  simp only [radial, div_pow, ← Finset.sum_div]
  have h : ‖x‖ ^ 2 = ∑ i, x i ^ 2 := by
    simpa [Real.norm_eq_abs] using EuclideanSpace.norm_sq_eq x
  rw [← h, div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))]

lemma radial_meas (i : Fin d) : Measurable (radial i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).continuous.measurable.div
    continuous_norm.measurable

lemma radial_lp (hf : MemLp f 2) (i : Fin d) : MemLp (radial i * f) 2 := by
  apply hf.mono ((radial_meas i).aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards with x
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (radial_bound i x)

end

end QM.Schrodinger.Basis
