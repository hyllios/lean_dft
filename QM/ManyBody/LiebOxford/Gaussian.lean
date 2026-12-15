/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Gaussian resolution of the Coulomb kernel

We keep the height of each probe at one. Its volume then compensates
the scale weight in the indirect-energy estimate.
-/

open Filter Set MeasureTheory GaussianFourier
open scoped Real InnerProductSpace ENNReal

namespace QM.ManyBody.LiebOxford
noncomputable section

/-- Physical space for the three-dimensional indirect-energy bound. -/
abbrev X := EuclideanSpace ℝ (Fin 3)

/-- Gaussian centered at `z`, at inverse length scale `t`. -/
def g (t : ℝ) (z x : X) : ℝ := Real.exp (-(π * t ^ 2) * ‖z - x‖ ^ 2)

theorem g_pos (t : ℝ) (z x : X) : 0 < g t z x := Real.exp_pos _

theorem g_le (t : ℝ) (z x : X) : g t z x ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  rw [neg_mul]
  exact neg_nonpos.mpr (by positivity)

private theorem gaussian {b : ℝ} (hb : 0 < b) (x : X) :
    ∫ z : X, Real.exp (-b * ‖z - x‖ ^ 2) = (√(π / b)) ^ 3 := by
  rw [integral_sub_right_eq_self (fun v : X => Real.exp (-b * ‖v‖ ^ 2)),
    integral_rexp_neg_mul_sq_norm hb, finrank_euclideanSpace_fin,
    Real.rpow_div_two_eq_sqrt _ (by positivity), Real.rpow_natCast]

theorem mass {t : ℝ} (ht : 0 < t) (x : X) : ∫ z, g t z x = 1 / t ^ 3 := by
  unfold g
  rw [gaussian (by positivity), show π / (π * t ^ 2) = (t ^ 2)⁻¹ by
    field_simp, Real.sqrt_inv, Real.sqrt_sq ht.le, inv_pow, one_div]

theorem mass' {t : ℝ} (ht : 0 < t) (z : X) : ∫ x, g t z x = 1 / t ^ 3 := by
  simpa only [g, norm_sub_rev z] using mass ht z

theorem integrable_g {t : ℝ} (ht : 0 < t) (z : X) : Integrable (g t z) := by
  by_contra hn
  have := mass' ht z
  rw [integral_undef hn] at this
  exact (by positivity : 0 < 1 / t ^ 3).ne this

private theorem squares (x y z : X) :
    ‖z - x‖ ^ 2 + ‖z - y‖ ^ 2 =
      2 * ‖z - (2 : ℝ)⁻¹ • (x + y)‖ ^ 2 + ‖x - y‖ ^ 2 / 2 := by
  simp only [norm_sub_sq_real, inner_smul_right, inner_add_right, norm_smul,
    Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), mul_pow, norm_add_sq_real]
  ring

/-- Joint center and scale variable. -/
abbrev Param := ℝ × X

/-- All positive scales and all centers, with Lebesgue measure. -/
def probes : Measure Param := (volume.restrict (Ioi 0)).prod volume

instance : SigmaFinite probes := by unfold probes; infer_instance

/-- Weighted product of two probes. -/
def kernel (u : Param) (x y : X) := 4 * u.1 ^ 3 * (g u.1 u.2 x * g u.1 u.2 y)

theorem overlap {t : ℝ} (ht : 0 < t) (x y : X) :
    ∫ z : X, kernel (t, z) x y =
      √2 * Real.exp (-(π / 2 * ‖x - y‖ ^ 2) * t ^ 2) := by
  let c := (2 : ℝ)⁻¹ • (x + y)
  let A := Real.exp (-(π / 2 * ‖x - y‖ ^ 2) * t ^ 2)
  have he (z : X) : g t z x * g t z y =
      A * Real.exp (-(π * (2 * t ^ 2)) * ‖z - c‖ ^ 2) := by
    unfold A g c
    rw [← Real.exp_add, ← Real.exp_add, ← mul_add, squares]
    ring_nf
  simp only [kernel, he, integral_const_mul]
  rw [gaussian (by positivity), show π / (π * (2 * t ^ 2)) = (2 * t ^ 2)⁻¹ by
    field_simp, Real.sqrt_inv, Real.sqrt_mul (by norm_num), Real.sqrt_sq ht.le]
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  change _ = √2 * A
  field_simp
  ring_nf
  rw [show √2 ^ 4 = 4 by rw [show 4 = 2 * 2 by rfl, pow_mul, hs]; norm_num]

theorem coulomb {x y : X} (h : x ≠ y) :
    ∫ t : ℝ in Ioi 0, (∫ z : X, kernel (t, z) x y) = ‖x - y‖⁻¹ := by
  have hp := norm_sub_pos_iff.mpr h
  have he := setIntegral_congr_fun (μ := volume) measurableSet_Ioi
    (fun t (ht : t ∈ Ioi (0 : ℝ)) => overlap ht x y)
  rw [he, integral_const_mul, integral_gaussian_Ioi,
    show π / (π / 2 * ‖x - y‖ ^ 2) = 2 / ‖x - y‖ ^ 2 by field_simp,
    Real.sqrt_div (by norm_num), Real.sqrt_sq hp.le]
  field_simp
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

end
end QM.ManyBody.LiebOxford
