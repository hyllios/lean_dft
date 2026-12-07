/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Integrals of the inverse-sixth-power kernel over a line and a plane

For `D > 0`,
* `integral_inv_sq_add_sq_pow_three`: `∫ x : ℝ, ((x² + D²)³)⁻¹ = 3π / (8 D⁵)`;
* `integral_inv_sq_add_sq_add_sq_pow_three`: `∫ p : ℝ × ℝ, ((p.1² + p.2² + D²)³)⁻¹ = π / (2 D⁴)`.

These are the integrals of `r⁻⁶`, with `r² = x² + D²` or `r² = ρ² + D²`, over a line or a plane
at distance `D`. They give the geometric powers `D⁻⁵` and `D⁻⁴` of the pairwise-additive dispersion
energy per length between parallel lines and per area between parallel planes.

The line integral uses the antiderivative
`x / (4D² (x² + D²)²) + 3x / (8D⁴ (x² + D²)) + 3 arctan (x/D) / (8D⁵)`. The plane integral uses
polar coordinates and `∫₀^∞ r / (r² + D²)³ dr = 1 / (4D⁴)`.
-/

open Real Set Filter Topology MeasureTheory

namespace LondonKernel

variable {D : ℝ}

/-- The antiderivative of `((x² + D²)³)⁻¹`. -/
noncomputable def lineAntideriv (D x : ℝ) : ℝ :=
  x / (4 * D ^ 2 * (x ^ 2 + D ^ 2) ^ 2) + 3 * x / (8 * D ^ 4 * (x ^ 2 + D ^ 2)) +
    3 / (8 * D ^ 5) * arctan (x / D)

lemma hasDerivAt_lineAntideriv (hD : 0 < D) (x : ℝ) :
    HasDerivAt (lineAntideriv D) ((x ^ 2 + D ^ 2) ^ 3)⁻¹ x := by
  have hq : 0 < x ^ 2 + D ^ 2 := by positivity
  have hD' := hD.ne'
  have h1 : HasDerivAt (fun x => x ^ 2 + D ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (D ^ 2)
  have h2 : HasDerivAt (fun x => (x ^ 2 + D ^ 2) ^ 2) (2 * (x ^ 2 + D ^ 2) * (2 * x)) x := by
    convert h1.pow 2 using 1; simp
  have hA := (hasDerivAt_id' x).div (h2.const_mul (4 * D ^ 2)) (by positivity)
  have hB := ((hasDerivAt_id' x).const_mul 3).div (h1.const_mul (8 * D ^ 4)) (by positivity)
  have hC := ((Real.hasDerivAt_arctan (x / D)).comp x
    ((hasDerivAt_id' x).div_const D)).const_mul (3 / (8 * D ^ 5))
  refine ((hA.add hB).add hC).congr_deriv ?_
  field_simp
  ring

lemma integrable_inv_sq_add_sq_pow_three (hD : 0 < D) :
    Integrable fun x : ℝ => ((x ^ 2 + D ^ 2) ^ 3)⁻¹ := by
  have hi : Integrable fun x : ℝ => (D ^ 6)⁻¹ * (1 + (x / D) ^ 2)⁻¹ := by
    refine Integrable.const_mul ?_ _
    exact (integrable_inv_one_add_sq.comp_div hD.ne')
  refine hi.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  have hq : 0 < x ^ 2 + D ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hR : (D ^ 6)⁻¹ * (1 + (x / D) ^ 2)⁻¹ = 1 / (D ^ 4 * (x ^ 2 + D ^ 2)) := by
    field_simp; ring
  rw [hR, inv_eq_one_div]
  apply one_div_le_one_div_of_le (by positivity)
  have hD2 : D ^ 2 ≤ x ^ 2 + D ^ 2 := by nlinarith [sq_nonneg x]
  have h4 : D ^ 4 ≤ (x ^ 2 + D ^ 2) ^ 2 := by nlinarith [mul_le_mul hD2 hD2 (by positivity) hq.le]
  nlinarith [mul_le_mul_of_nonneg_right h4 hq.le]

section limits

variable {l : Filter ℝ} (hl : Tendsto (fun x : ℝ => |x|) l atTop)
include hl

lemma tendsto_inv_sq_add_sq (D : ℝ) : Tendsto (fun x : ℝ => (x ^ 2 + D ^ 2)⁻¹) l (𝓝 0) := by
  refine tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ ?_)
  have : (fun x : ℝ => x ^ 2) = fun x => |x| ^ 2 := by funext x; rw [sq_abs]
  rw [this]
  exact (tendsto_pow_atTop two_ne_zero).comp hl

lemma tendsto_div_sq_add_sq (D : ℝ) : Tendsto (fun x : ℝ => x / (x ^ 2 + D ^ 2)) l (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ => |x|⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp hl
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [hl.eventually_gt_atTop 0] with x hx
  have hq : 0 < x ^ 2 + D ^ 2 := by rw [← sq_abs x]; positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hq]
  rw [div_le_iff₀ (by positivity), ← sq_abs x]
  field_simp
  nlinarith [sq_nonneg D]

lemma tendsto_lineAntideriv_rational {D : ℝ} (hD : D ≠ 0) :
    Tendsto (fun x : ℝ => x / (4 * D ^ 2 * (x ^ 2 + D ^ 2) ^ 2) +
      3 * x / (8 * D ^ 4 * (x ^ 2 + D ^ 2))) l (𝓝 0) := by
  have h1 := tendsto_div_sq_add_sq hl D
  have h2 := tendsto_inv_sq_add_sq hl D
  have := ((h1.mul h2).const_mul (4 * D ^ 2)⁻¹).add (h1.const_mul (3 / (8 * D ^ 4)))
  simp only [mul_zero, add_zero] at this
  refine this.congr fun x => ?_
  have hq : x ^ 2 + D ^ 2 ≠ 0 := by positivity
  field_simp

end limits

lemma tendsto_lineAntideriv_atTop (hD : 0 < D) :
    Tendsto (lineAntideriv D) atTop (𝓝 (3 / (8 * D ^ 5) * (π / 2))) := by
  have ha : Tendsto (fun x : ℝ => arctan (x / D)) atTop (𝓝 (π / 2)) :=
    (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp
      (tendsto_id.atTop_div_const hD)
  have := (tendsto_lineAntideriv_rational tendsto_abs_atTop_atTop hD.ne').add
    (ha.const_mul (3 / (8 * D ^ 5)))
  rw [zero_add] at this
  exact this

lemma tendsto_lineAntideriv_atBot (hD : 0 < D) :
    Tendsto (lineAntideriv D) atBot (𝓝 (-(3 / (8 * D ^ 5) * (π / 2)))) := by
  have ha : Tendsto (fun x : ℝ => arctan (x / D)) atBot (𝓝 (-(π / 2))) :=
    (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atBot).comp
      (tendsto_id.atBot_div_const hD)
  have := (tendsto_lineAntideriv_rational tendsto_abs_atBot_atTop hD.ne').add
    (ha.const_mul (3 / (8 * D ^ 5)))
  rw [zero_add, mul_neg] at this
  exact this

/-- **The inverse-sixth-power kernel on a line.** `∫ ((x² + D²)³)⁻¹ dx = 3π / (8 D⁵)`. -/
theorem integral_inv_sq_add_sq_pow_three (hD : 0 < D) :
    ∫ x : ℝ, ((x ^ 2 + D ^ 2) ^ 3)⁻¹ = 3 * π / (8 * D ^ 5) := by
  rw [integral_of_hasDerivAt_of_tendsto (hasDerivAt_lineAntideriv hD)
    (integrable_inv_sq_add_sq_pow_three hD) (tendsto_lineAntideriv_atBot hD)
    (tendsto_lineAntideriv_atTop hD)]
  ring

/-- `∫₀^∞ r / (r² + D²)³ dr = 1 / (4 D⁴)`. -/
theorem integral_Ioi_mul_inv_sq_add_sq_pow_three (hD : 0 < D) :
    ∫ r in Ioi (0 : ℝ), r * ((r ^ 2 + D ^ 2) ^ 3)⁻¹ = 1 / (4 * D ^ 4) := by
  have hderiv : ∀ r ∈ Ici (0 : ℝ), HasDerivAt (fun r => -(1 / 4) * ((r ^ 2 + D ^ 2) ^ 2)⁻¹)
      (r * ((r ^ 2 + D ^ 2) ^ 3)⁻¹) r := by
    intro r _
    have hq : 0 < r ^ 2 + D ^ 2 := by positivity
    have h1 : HasDerivAt (fun x => x ^ 2 + D ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).add_const (D ^ 2)
    have h2 : HasDerivAt (fun x => (x ^ 2 + D ^ 2) ^ 2) (2 * (r ^ 2 + D ^ 2) * (2 * r)) r := by
      convert h1.pow 2 using 1; simp
    refine ((h2.inv (by positivity)).const_mul (-(1 / 4))).congr_deriv ?_
    field_simp
    ring
  have hlim : Tendsto (fun r : ℝ => -(1 / 4) * ((r ^ 2 + D ^ 2) ^ 2)⁻¹) atTop (𝓝 0) := by
    have h := tendsto_inv_sq_add_sq tendsto_abs_atTop_atTop D
    have := (h.mul h).const_mul (-(1 / 4) : ℝ)
    simp only [mul_zero] at this
    refine this.congr fun r => ?_
    rw [← mul_inv, ← pow_two]
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun r hr => by
    have := hr.out; positivity) hlim]
  field_simp
  ring

/-- **The inverse-sixth-power kernel on a plane.**
`∫ ((x² + y² + D²)³)⁻¹ dx dy = π / (2 D⁴)`. -/
theorem integral_inv_sq_add_sq_add_sq_pow_three (hD : 0 < D) :
    ∫ p : ℝ × ℝ, ((p.1 ^ 2 + p.2 ^ 2 + D ^ 2) ^ 3)⁻¹ = π / (2 * D ^ 4) := by
  rw [← integral_comp_polarCoord_symm]
  have hcongr : ∀ p ∈ polarCoord.target,
      p.1 • ((((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 + D ^ 2) ^ 3)⁻¹) =
        p.1 * ((p.1 ^ 2 + D ^ 2) ^ 3)⁻¹ * (1 : ℝ) := by
    intro p _
    simp only [polarCoord_symm_apply, smul_eq_mul, mul_one]
    congr 3
    rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
  rw [setIntegral_congr_fun (polarCoord.open_target.measurableSet) hcongr, polarCoord_target,
    Measure.volume_eq_prod, setIntegral_prod_mul (fun r => r * ((r ^ 2 + D ^ 2) ^ 3)⁻¹)
      (fun _ => (1 : ℝ)), integral_Ioi_mul_inv_sq_add_sq_pow_three hD]
  simp only [integral_const, smul_eq_mul, mul_one]
  rw [measureReal_def, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith [pi_pos])]
  field_simp
  ring

end LondonKernel
