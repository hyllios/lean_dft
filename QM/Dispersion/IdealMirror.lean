/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Analysis.SpecialFunctions.Lifshitz
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.ZetaValues
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Ideal-mirror normalization of the retarded Lifshitz energy

## Main results

* `idealMirrorEnergy_eq` evaluates the two-polarization zero-temperature integral.
-/

open Real Set MeasureTheory Filter Topology

namespace QM.Dispersion

private noncomputable abbrev halfLine := volume.restrict (Ioi (0 : ℝ))

private noncomputable def radius (y q : ℝ) : ℝ := √(q ^ 2 + y ^ 2)

private lemma radius_ge (y q : ℝ) : q ≤ radius y q :=
  Real.le_sqrt_of_sq_le (by linarith [sq_nonneg y])

private lemma radial_integral {b y : ℝ} (hb : 0 < b) (hy : 0 < y) :
    ∫ q in Ioi (0 : ℝ), q * exp (-(b * radius y q)) =
      (y / b + 1 / b ^ 2) * exp (-(b * y)) := by
  let F := fun r : ℝ => -(r / b + 1 / b ^ 2) * exp (-(b * r))
  have hd (q : ℝ) : HasDerivAt (fun q => F (radius y q)) (q * exp (-(b * radius y q))) q := by
    have hpos : 0 < q ^ 2 + y ^ 2 := by positivity
    have hr : radius y q ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    have h := ((((hasDerivAt_id' q).pow 2).add_const (y ^ 2)).sqrt hpos.ne')
    refine ((Lifshitz.hasDerivAt_mul_exp_antideriv hb (radius y q)).comp q h).congr_deriv ?_
    change radius y q * exp (-(b * radius y q)) * (_ / (2 * radius y q)) = _
    field_simp
    ring
  have ht := (Lifshitz.tendsto_mul_exp_antideriv hb).comp
    (tendsto_atTop_mono (radius_ge y) tendsto_id)
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0) (fun q _ => hd q)
    (fun q hq => mul_nonneg (le_of_lt hq) (exp_pos _).le) ht]
  simp [F, radius, Real.sqrt_sq hy.le]
  ring

private lemma tail_integral {b : ℝ} (hb : 0 < b) :
    ∫ y in Ioi (0 : ℝ), (y / b + 1 / b ^ 2) * exp (-(b * y)) = 2 / b ^ 3 := by
  have hi := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0
  have he := integral_exp_mul_Ioi (neg_lt_zero.mpr hb) 0
  simp only [neg_mul, mul_zero, exp_zero, neg_div_neg_eq] at hi he
  have eqn (y : ℝ) : (y / b + 1 / b ^ 2) * exp (-(b * y)) =
      b⁻¹ * (y * exp (-(b * y))) + (1 / b ^ 2) * exp (-(b * y)) := by ring
  simp only [eqn]
  rw [integral_add ((Lifshitz.integrableOn_Ioi_mul_exp_neg_mul hb).const_mul _) (hi.const_mul _),
    integral_const_mul, integral_const_mul, Lifshitz.integral_Ioi_mul_exp_neg_mul hb, he]
  ring

private lemma quadrant_pos : ∀ᵐ z ∂halfLine.prod halfLine, 0 < z.1 ∧ 0 < z.2 := by
  apply (Measure.ae_prod_iff_ae_ae (p := fun z : ℝ × ℝ => 0 < z.1 ∧ 0 < z.2)
    (show MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) from
      measurableSet_Ioi.prod measurableSet_Ioi)).2
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with q hq
  exact ⟨hy, hq⟩

private noncomputable def radialMode (b : ℝ) (z : ℝ × ℝ) := z.2 * exp (-(b * radius z.1 z.2))

private lemma mode_integrable {b : ℝ} (hb : 0 < b) :
    Integrable (radialMode b) (halfLine.prod halfLine) := by
  have h := (integrableOn_exp_mul_Ioi (show -(b / 2) < 0 by linarith) 0).mul_prod
    (Lifshitz.integrableOn_Ioi_mul_exp_neg_mul (show 0 < b / 2 by linarith))
  refine h.mono' (by unfold radialMode radius; fun_prop) ?_
  filter_upwards [quadrant_pos] with z hz
  have h₁ := radius_ge z.1 z.2
  have h₂ : z.1 ≤ radius z.1 z.2 := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg z.2])
  simp only [radialMode, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hz.2.le (exp_pos _).le)]
  simp only [← mul_left_comm z.2, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ hz.2.le
  apply exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hb.le]

private lemma mode_integral {b : ℝ} (hb : 0 < b) :
    ∫ z, radialMode b z ∂halfLine.prod halfLine = 2 / b ^ 3 := by
  rw [integral_prod _ (mode_integrable hb)]
  exact (setIntegral_congr_fun measurableSet_Ioi (fun y hy => radial_integral hb hy)).trans
    (tail_integral hb)

private noncomputable def mirrorLog (D : ℝ) (z : ℝ × ℝ) :=
  z.2 * log (1 - exp (-(2 * D * radius z.1 z.2)))

private lemma mirror_integral {D : ℝ} (hD : 0 < D) :
    ∫ z, mirrorLog D z ∂halfLine.prod halfLine = -π ^ 4 / (360 * D ^ 3) := by
  let k (n : ℕ) := (n : ℝ) + 1
  let b (n : ℕ) := 2 * D * k n
  let f (n : ℕ) (z : ℝ × ℝ) := (k n)⁻¹ * radialMode (b n) z
  have hk (n : ℕ) : 0 < k n := by dsimp [k]; positivity
  have hb (n : ℕ) : 0 < b n := by dsimp [b]; positivity [hk n]
  have hi (n : ℕ) : Integrable (f n) (halfLine.prod halfLine) :=
    (mode_integrable (hb n)).const_mul _
  have hev (n : ℕ) : ∫ z, f n z ∂halfLine.prod halfLine =
      (1 / (4 * D ^ 3)) * (1 / (k n) ^ 4) := by
    simp only [f, integral_const_mul, mode_integral (hb n), b]
    ring
  have hz : HasSum (fun n => 1 / (k n) ^ 4) (π ^ 4 / 90) := by
    simpa [k] using (hasSum_nat_add_iff' (f := fun n : ℕ => 1 / (n : ℝ) ^ 4) 1).2 hasSum_zeta_four
  have hn (n : ℕ) : ∫ z, ‖f n z‖ ∂halfLine.prod halfLine = ∫ z, f n z ∂halfLine.prod halfLine := by
    apply integral_congr_ae
    filter_upwards [quadrant_pos] with z h
    exact Real.norm_of_nonneg
      (mul_nonneg (inv_nonneg.mpr (hk n).le) (mul_nonneg h.2.le (exp_pos _).le))
  have ht := integral_tsum_of_summable_integral_norm hi (by
    simp only [hn, hev]
    exact hz.summable.mul_left _)
  have heq : (fun z => ∑' n, f n z) =ᵐ[halfLine.prod halfLine] fun z => -mirrorLog D z := by
    filter_upwards [quadrant_pos] with z h
    let x := exp (-(2 * D * radius z.1 z.2))
    have hx : |x| < 1 := by
      rw [abs_of_pos (exp_pos _)]
      exact exp_lt_one_iff.mpr (by nlinarith [mul_pos hD (h.2.trans_le (radius_ge z.1 z.2))])
    have ht' := (hasSum_pow_div_log_of_abs_lt_one hx).mul_left z.2
    have he (n : ℕ) : f n z = z.2 * (x ^ (n + 1) / k n) := by
      unfold f radialMode b k x
      rw [← exp_nat_mul]
      push_cast
      ring_nf
    calc
      _ = ∑' n, z.2 * (x ^ (n + 1) / k n) := tsum_congr he
      _ = _ := by rw [ht'.tsum_eq]; unfold mirrorLog x; ring
  rw [integral_congr_ae heq, integral_neg] at ht
  simp only [hev, tsum_mul_left, hz.tsum_eq] at ht
  rw [← neg_inj, ← ht]
  ring

/-- Absolute integrability in imaginary wave number and transverse momentum. -/
private lemma mirror_integrable {D : ℝ} (hD : 0 < D) :
    Integrable (mirrorLog D) (halfLine.prod halfLine) := by
  by_contra h
  have := mirror_integral hD
  rw [integral_undef h] at this
  have hp := Real.pi_pos
  have hn : -π ^ 4 / (360 * D ^ 3) < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr (pow_pos hp _)) (by positivity)
  exact hn.ne this.symm

/-- Absolute integrability in the physical frequency and momentum variables. -/
theorem idealMirror_integrable {c D : ℝ} (hc : 0 < c) (hD : 0 < D) :
    Integrable (fun z : ℝ × ℝ => z.2 * log
      (1 - exp (-(2 * D * √(z.2 ^ 2 + (z.1 / c) ^ 2)))))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  let f := mirrorLog D
  have hi := mirror_integrable hD
  have H := (integrable_prod_iff' hi.aestronglyMeasurable).mp hi
  have he (ξ : ℝ) : ξ / c = c⁻¹ * ξ := by ring
  simp_rw [he]
  change Integrable (fun z : ℝ × ℝ => f (c⁻¹ * z.1, z.2)) (halfLine.prod halfLine)
  apply (integrable_prod_iff' (by
    apply Measurable.aestronglyMeasurable
    unfold f mirrorLog radius
    fun_prop)).2
  constructor
  · filter_upwards [H.1] with q hq
    apply (integrableOn_Ioi_comp_mul_left_iff (fun ξ => f (ξ, q)) 0 (inv_pos.mpr hc)).2
    rw [mul_zero]
    exact hq
  · have eqn (q : ℝ) : (∫ ξ in Ioi (0 : ℝ), ‖f (c⁻¹ * ξ, q)‖) =
        c * ∫ ξ in Ioi (0 : ℝ), ‖f (ξ, q)‖ := by
      simpa only [mul_zero, inv_inv, smul_eq_mul] using
        integral_comp_mul_left_Ioi (fun ξ => ‖f (ξ, q)‖) 0 (inv_pos.mpr hc)
    simp only [eqn]
    exact H.2.const_mul c

/-- Two-polarization ideal-mirror vacuum energy per unit area. -/
noncomputable def idealMirrorEnergy (ℏ c D : ℝ) :=
  ℏ / (2 * π ^ 2) * ∫ ξ in Ioi (0 : ℝ), ∫ q in Ioi (0 : ℝ),
    q * log (1 - exp (-(2 * D * √(q ^ 2 + (ξ / c) ^ 2))))

theorem idealMirrorEnergy_eq (ℏ : ℝ) {c D : ℝ} (hc : 0 < c) (hD : 0 < D) :
    idealMirrorEnergy ℏ c D = -(π ^ 2 * ℏ * c) / (720 * D ^ 3) := by
  let f := fun y : ℝ => ∫ q in Ioi (0 : ℝ), mirrorLog D (y, q)
  have h := integral_comp_mul_left_Ioi f 0 (inv_pos.mpr hc)
  simp only [mul_zero, inv_inv, smul_eq_mul] at h
  unfold idealMirrorEnergy
  have hdiv (x : ℝ) : x / c = c⁻¹ * x := by ring
  simp_rw [hdiv]
  change ℏ / (2 * π ^ 2) * (∫ ξ in Ioi (0 : ℝ), f (c⁻¹ * ξ)) = _
  rw [h]
  change ℏ / (2 * π ^ 2) * (c * ∫ y, ∫ q, mirrorLog D (y, q) ∂halfLine ∂halfLine) = _
  rw [← integral_prod _ (mirror_integrable hD), mirror_integral hD]
  field_simp
  ring

end QM.Dispersion
