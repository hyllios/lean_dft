/-
Copyright (c) 2026 Mihály A. Csirik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mihály A. Csirik, lean_dft contributors
-/
import QM.ManyBody.Localization.Geometry
import ForMathlib.Analysis.NewtonPotential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Radial Dirichlet trials for Coulomb localization

The reduced sine orbital has unit mass and kinetic energy π²/r². Its Newton
potential is 1/t outside the ball. A bounded background gives an explicit loss.

## Main results

* `sum_reduced_kinetic` realizes the localization kinetic sum.
* `orbital_potential_eq_point` gives the exterior potential of each trial.
-/

open MeasureTheory Set Real.NewtonPotential
open scoped ContDiff

namespace QM.ManyBody.Localization

/-- The reduced radial profile, so the three-dimensional orbital away from
the centre is `reduced r s / (sqrt (4*pi) * s)`. -/
noncomputable def reduced (r s : ℝ) : ℝ :=
  Real.sqrt (2 / r) * Real.sin ((Real.pi / r) * s)

theorem reduced_contDiff (r : ℝ) : ContDiff ℝ ∞ (reduced r) := by
  exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

theorem reduced_zero (r : ℝ) : reduced r 0 = 0 := by
  simp [reduced]

theorem reduced_endpoint {r : ℝ} (hr : 0 < r) : reduced r r = 0 := by
  simp [reduced, hr.ne']

theorem reduced_hasDerivAt (r s : ℝ) :
    HasDerivAt (reduced r)
      (Real.sqrt (2 / r) * ((Real.pi / r) * Real.cos ((Real.pi / r) * s))) s := by
  change HasDerivAt (fun y => Real.sqrt (2 / r) * Real.sin ((Real.pi / r) * y)) _ s
  simpa only [id_eq, mul_one, mul_assoc, mul_left_comm, mul_comm] using
    (((hasDerivAt_id s).const_mul (Real.pi / r)).sin.const_mul (Real.sqrt (2 / r)))

theorem reduced_deriv (r s : ℝ) :
    deriv (reduced r) s =
      Real.sqrt (2 / r) * ((Real.pi / r) * Real.cos ((Real.pi / r) * s)) :=
  (reduced_hasDerivAt r s).deriv

theorem scaled_sin_sq_integral {r : ℝ} (hr : 0 < r) :
    ∫ s in Icc (0 : ℝ) r, Real.sin ((Real.pi / r) * s) ^ 2 = r / 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr.le,
    intervalIntegral.integral_comp_mul_left (fun x : ℝ => Real.sin x ^ 2)
      (div_ne_zero Real.pi_ne_zero hr.ne'), integral_sin_sq]
  simp only [mul_zero, div_mul_cancel₀ _ hr.ne', Real.sin_zero, zero_mul,
    Real.sin_pi, sub_zero, zero_add, smul_eq_mul, inv_div]
  field_simp

theorem scaled_cos_sq_integral {r : ℝ} (hr : 0 < r) :
    ∫ s in Icc (0 : ℝ) r, Real.cos ((Real.pi / r) * s) ^ 2 = r / 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr.le,
    intervalIntegral.integral_comp_mul_left (fun x : ℝ => Real.cos x ^ 2)
      (div_ne_zero Real.pi_ne_zero hr.ne'), integral_cos_sq]
  simp only [mul_zero, div_mul_cancel₀ _ hr.ne', Real.sin_zero, mul_zero,
    Real.sin_pi, sub_zero, zero_add, smul_eq_mul, inv_div]
  field_simp

theorem reduced_normalized {r : ℝ} (hr : 0 < r) :
    ∫ s in Icc (0 : ℝ) r, reduced r s ^ 2 = 1 := by
  simp_rw [reduced, mul_pow, Real.sq_sqrt (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr.le)]
  rw [integral_const_mul, scaled_sin_sq_integral hr]
  field_simp

theorem reduced_kinetic {r : ℝ} (hr : 0 < r) :
    ∫ s in Icc (0 : ℝ) r, deriv (reduced r) s ^ 2 = Real.pi ^ 2 / r ^ 2 := by
  simp_rw [reduced_deriv, mul_pow,
    Real.sq_sqrt (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr.le)]
  rw [integral_const_mul, integral_const_mul, scaled_cos_sq_integral hr]
  field_simp

/-- The one-dimensional radial mass, including the polar Jacobian. -/
noncomputable def mass (r : ℝ) : ℝ → ℝ :=
  (Icc 0 r).indicator (fun s => reduced r s ^ 2)

theorem mass_nonnegative (r s : ℝ) : 0 ≤ mass r s := by
  exact indicator_nonneg (fun s _ => sq_nonneg (reduced r s)) _

theorem mass_integrable (r : ℝ) : Integrable (mass r) := by
  apply (integrable_indicator_iff measurableSet_Icc).2
  exact ((reduced_contDiff r).continuous.pow 2).integrableOn_Icc

theorem mass_measurable (r : ℝ) : Measurable (mass r) :=
  ((reduced_contDiff r).continuous.pow 2).measurable.indicator measurableSet_Icc

theorem mass_normalized {r : ℝ} (hr : 0 < r) : ∫ s, mass r s = 1 := by
  rw [mass, integral_indicator measurableSet_Icc, reduced_normalized hr]

theorem mass_support (r s : ℝ) (hs : s ∉ Icc 0 r) : mass r s = 0 := by
  simp [mass, hs]

local notation "Space" => EuclideanSpace ℝ (Fin 3)

/-- The zero-extended radial orbital. The value at the centre is irrelevant
to the associated Sobolev and L² classes and is chosen to be zero. -/
noncomputable def orbital (c : Space) (r : ℝ) (x : Space) : ℝ :=
  if dist x c ≤ r then reduced r (dist x c) / (Real.sqrt (4 * Real.pi) * dist x c)
  else 0

noncomputable def density (c : Space) (r : ℝ) (x : Space) : ℝ := orbital c r x ^ 2

theorem orbital_zero_outside (c x : Space) (r : ℝ) (hx : r < dist x c) :
    orbital c r x = 0 := by
  simp [orbital, not_le_of_gt hx]

theorem orbital_zero_boundary (c x : Space) {r : ℝ} (hr : 0 < r)
    (hx : dist x c = r) : orbital c r x = 0 := by
  simp [orbital, hx, reduced_endpoint hr]

theorem orbital_zero_of_radius_le (c x : Space) {r : ℝ} (hr : 0 < r)
    (hx : r ≤ dist x c) : orbital c r x = 0 := by
  rcases eq_or_lt_of_le hx with hx | hx
  · exact orbital_zero_boundary c x hr hx.symm
  · exact orbital_zero_outside c x r hx

theorem density_nonnegative (c : Space) (r : ℝ) (x : Space) : 0 ≤ density c r x :=
  sq_nonneg _

theorem density_zero_outside (c x : Space) (r : ℝ) (hx : r < dist x c) :
    density c r x = 0 := by
  simp [density, orbital_zero_outside c x r hx]

theorem density_radial_mass (c x : Space) (r : ℝ) :
    4 * Real.pi * dist x c ^ 2 * density c r x = mass r (dist x c) := by
  by_cases hx : dist x c ≤ r
  · by_cases hc : dist x c = 0
    · have hr0 : 0 ≤ r := by simpa only [hc] using hx
      simp [density, orbital, mass, hc, hr0, reduced_zero]
    · simp only [density, orbital, hx, ite_true, mass,
        indicator_of_mem (show dist x c ∈ Icc 0 r from ⟨dist_nonneg, hx⟩), div_pow,
        mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 4 * Real.pi)]
      field_simp
  · simp [density, orbital, mass, hx]

theorem orbital_backgroundLoss_bound {r ρ : ℝ} (hr : 0 < r)
    (hrhalf : r ≤ 1 / 2) (hρ : 0 ≤ ρ) :
    backgroundLoss (mass r) r ρ ≤ Real.pi / 2 * ρ := by
  have hb := backgroundLoss_bound (mass r) (mass_integrable r)
    (mass_nonnegative r) (mass_normalized hr) hr.le hρ
  have hrsq : r ^ 2 ≤ 1 / 4 := by nlinarith
  have hm := mul_le_mul_of_nonneg_left hrsq
    (by positivity : 0 ≤ 2 * Real.pi * ρ)
  nlinarith

theorem orbital_potential_eq_point {r t : ℝ} (hr : 0 < r) (ht : r ≤ t) :
    potential (mass r) t = 1 / t :=
  potential_eq_point_outside (mass r) (mass_support r) (mass_normalized hr) ht

theorem orbital_weightedBackgroundLoss_bound {r ρ : ℝ} (hr : 0 < r)
    (hrhalf : r ≤ 1 / 2) (hρ : 0 ≤ ρ) (weight : ℝ → ℝ)
    (hweight : ∀ t ∈ Icc 0 r, 0 ≤ weight t ∧ weight t ≤ 1) :
    weightedBackgroundLoss (mass r) r ρ weight ≤ Real.pi / 2 * ρ := by
  have hb := weightedBackgroundLoss_bound (mass r) (mass_integrable r)
    (mass_nonnegative r) (mass_normalized hr) hr.le hρ weight hweight
  have hrsq : r ^ 2 ≤ 1 / 4 := by nlinarith
  have hm := mul_le_mul_of_nonneg_left hrsq
    (by positivity : 0 ≤ 2 * Real.pi * ρ)
  nlinarith

/-- The model kinetic sum is exactly the sum of the reduced Dirichlet energies. -/
theorem sum_reduced_kinetic {P : ℕ} (c : Fin P → Space) (hc : Function.Injective c) :
    (∑ i, ∫ s in Icc (0 : ℝ) (radius c i), deriv (reduced (radius c i)) s ^ 2) =
      kineticSum c := by
  simp only [kineticSum, div_pow, reduced_kinetic (radius_pos c hc _)]

end QM.ManyBody.Localization
