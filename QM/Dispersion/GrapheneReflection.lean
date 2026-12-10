/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Dispersion.SternSheet
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Nonretarded reflection for neutral graphene and metallic sheets

## Main results

* `sheetDeterminantRatio` factors the two-sheet RPA determinant.
* `grapheneEnergy_law` identifies the finite positive coefficient of the inverse-cube law.
* `metalSheetEnergy_eq_stern` identifies the metallic specialization.
* `integrable_runningGraphene` and `tendsto_runningGrapheneEnergy` give convergence and the
  inverse-logarithmic correction for two sheets with logarithmically growing velocity.
-/

open Real Set MeasureTheory

namespace QM.Dispersion

/-- Screen an isolated dimensionless density response. -/
noncomputable def sheetScreen (u : ℝ) := u / (1 + u)

theorem sheetDeterminantRatio {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (q D : ℝ) :
    ((1 + u) * (1 + v) - u * v * exp (-(2 * q * D))) / ((1 + u) * (1 + v)) =
      1 - sheetScreen u * sheetScreen v * exp (-(2 * q * D)) := by
  unfold sheetScreen
  field_simp

/-- The diagonal entries screen the two isolated sheets and the off-diagonal entries
propagate each bare response across the gap. -/
theorem sheetResponseMatrix_det {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (q D : ℝ) :
    Matrix.det (!![1 + u, u * exp (-(q * D)); v * exp (-(q * D)), 1 + v]) /
      ((1 + u) * (1 + v)) = 1 - sheetScreen u * sheetScreen v * exp (-(2 * q * D)) := by
  rw [← sheetDeterminantRatio hu hv]
  simp only [Matrix.det_fin_two_of]
  rw [show -(2 * q * D) = -(q * D) + -(q * D) by ring, exp_add]
  ring

/-- Longitudinal reflection of neutral graphene from the Dirac imaginary-frequency response. -/
noncomputable def grapheneReflection (g v q ξ : ℝ) :=
  sheetScreen (g * q / √((v * q) ^ 2 + ξ ^ 2))

/-- Screened Stern response in physical momentum and frequency. -/
noncomputable def metalReflection (q ξ : ℝ) := sternReflection q (ξ / √q)

/-- The metal--graphene RPA determinant uses the Stern and Dirac responses at the
same physical momentum and frequency. -/
theorem mixedSheetDeterminant {g v q : ℝ} (hg : 0 < g) (hq : 0 < q) (ξ D : ℝ) :
    let P := 1 - √(1 - q / sternFocalMean q (ξ / √q) ^ 2)
    let u := 2 * P / q
    let w := g * q / √((v * q) ^ 2 + ξ ^ 2)
    ((1 + u) * (1 + w) - u * w * exp (-(2 * q * D))) / ((1 + u) * (1 + w)) =
      1 - metalReflection q ξ * grapheneReflection g v q ξ * exp (-(2 * q * D)) := by
  dsimp only
  let P := 1 - √(1 - q / sternFocalMean q (ξ / √q) ^ 2)
  have hp : 0 ≤ P := by
    apply sub_nonneg.mpr
    apply (Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 1)).2
    linarith [div_nonneg hq.le (sq_nonneg (sternFocalMean q (ξ / √q)))]
  have he : sheetScreen (2 * P / q) = metalReflection q ξ := by
    unfold metalReflection
    rw [sternReflection_eq_screened hq]
    change (2 * P / q) / (1 + 2 * P / q) = 2 * P / (q + 2 * P)
    field_simp
  change ((1 + 2 * P / q) * _ - (2 * P / q) * _ * _) / ((1 + 2 * P / q) * _) = _
  rw [sheetDeterminantRatio (show 0 ≤ 2 * P / q by positivity) (by positivity), he]
  rfl

/-- Nonretarded two-sheet energy with independent momentum-dependent reflection amplitudes. -/
noncomputable def sheetReflectionEnergy (l r : ℝ → ℝ → ℝ) (ℏ D : ℝ) :=
  ℏ / (4 * π ^ 2) * ∫ q in Ioi (0 : ℝ), q * ∫ ξ in Ioi (0 : ℝ),
    log (1 - l q ξ * r q ξ * exp (-(2 * D * q)))

theorem metalSheetEnergy_eq_stern (ℏ D : ℝ) :
    sheetReflectionEnergy metalReflection metalReflection ℏ D = sternSheetEnergy ℏ D := by
  unfold sheetReflectionEnergy metalReflection sternSheetEnergy
  change _ = -(ℏ / (4 * π ^ 2)) * ∫ q in Ioi (0 : ℝ), q * ∫ ξ in Ioi (0 : ℝ),
    -log (1 - (exp (-(D * q)) * sternReflection q (ξ / √q)) ^ 2)
  simp_rw [mul_pow, ← exp_nat_mul, integral_neg, mul_neg, integral_neg]
  simp only [neg_mul_neg]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro q _
  dsimp only
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro ξ _
  push_cast
  ring_nf

private noncomputable def profile (a w : ℝ) := a / (a + √(1 + w ^ 2))

private lemma graphene_scaled {g v q : ℝ} (hg : 0 < g) (hv : 0 < v) (hq : 0 < q) (w : ℝ) :
    grapheneReflection g v q (v * q * w) = profile (g / v) w := by
  unfold grapheneReflection sheetScreen profile
  rw [show (v * q) ^ 2 + (v * q * w) ^ 2 = (v * q) ^ 2 * (1 + w ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_pos hv hq).le]
  have hw : 0 < √(1 + w ^ 2) := by positivity
  field_simp
  ring

private noncomputable def loss (a u w : ℝ) := -log (1 - profile a w ^ 2 * exp (-2 * u))

private lemma loss_bounds {a u : ℝ} (ha : 0 < a) (hu : 0 < u) (w : ℝ) :
    0 < loss a u w ∧ loss a u w ≤
      (a ^ 2 / (1 - (a / (a + 1)) ^ 2)) * (1 + w ^ 2)⁻¹ * exp (-2 * u) := by
  let R := a / (a + 1)
  have hr : 0 < R := by dsimp [R]; positivity
  have hr' : R < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hs : 1 ≤ √(1 + w ^ 2) := le_sqrt_of_sq_le (by nlinarith [sq_nonneg w])
  have hsp : 0 < √(1 + w ^ 2) := by linarith
  have hp : 0 < profile a w := by unfold profile; positivity
  have hpr : profile a w ≤ R := div_le_div_of_nonneg_left ha.le (by linarith) (by linarith)
  have hex : exp (-2 * u) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  let x := profile a w ^ 2 * exp (-2 * u)
  have hx : 0 < x := by dsimp [x]; positivity
  have hxr : x ≤ R ^ 2 := (mul_le_of_le_one_right (sq_nonneg _) hex).trans
    ((sq_le_sq₀ hp.le hr.le).2 hpr)
  have hR : 0 < 1 - R ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hr') (by linarith : 0 < 1 + R)]
  have h1 : 0 < 1 - x := by linarith
  have hh : profile a w ≤ a / √(1 + w ^ 2) :=
    div_le_div_of_nonneg_left ha.le hsp (by linarith)
  have hh' := (sq_le_sq₀ hp.le (div_nonneg ha.le hsp.le)).2 hh
  rw [div_pow, Real.sq_sqrt (by positivity)] at hh'
  change 0 < -log (1 - x) ∧ -log (1 - x) ≤ _
  refine ⟨neg_pos.mpr (log_neg h1 (by linarith)), ?_⟩
  calc
    _ ≤ (1 - x)⁻¹ - 1 := by linarith [one_sub_inv_le_log_of_pos h1]
    _ = x / (1 - x) := by field_simp; ring
    _ ≤ x / (1 - R ^ 2) := div_le_div_of_nonneg_left hx.le hR (by linarith)
    _ ≤ (a ^ 2 / (1 + w ^ 2) * exp (-2 * u)) / (1 - R ^ 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh' (exp_pos _).le) hR.le
    _ = _ := by dsimp [R]; ring

private noncomputable def radialLoss (a u : ℝ) := u ^ 2 * ∫ w in Ioi (0 : ℝ), loss a u w

private lemma loss_integrable {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    IntegrableOn (loss a u) (Ioi 0) := by
  have he := ((integrable_inv_one_add_sq.integrableOn (s := Ioi 0)).const_mul
    (a ^ 2 / (1 - (a / (a + 1)) ^ 2))).mul_const (exp (-2 * u))
  apply he.mono' (by apply Measurable.aestronglyMeasurable; unfold loss profile; fun_prop)
  filter_upwards with w
  rw [Real.norm_of_nonneg (loss_bounds ha hu w).1.le]
  exact (loss_bounds ha hu w).2

private lemma positive_integral {f : ℝ → ℝ} (hi : IntegrableOn f (Ioi 0))
    (hf : ∀ x ∈ Ioi 0, 0 < f x) : 0 < ∫ x in Ioi (0 : ℝ), f x := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae _ hi).2
  · have hs : Function.support f ∩ Ioi 0 = Ioi 0 :=
      inter_eq_right.mpr fun x hx => (hf x hx).ne'
    simp [hs, volume_Ioi]
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    exact (hf x hx).le

private lemma radial_integrable {a : ℝ} (ha : 0 < a) : IntegrableOn (radialLoss a) (Ioi 0) := by
  let K := a ^ 2 / (1 - (a / (a + 1)) ^ 2)
  let J := ∫ w in Ioi (0 : ℝ), (1 + w ^ 2)⁻¹
  have hi : IntegrableOn (fun u : ℝ => u ^ 2 * exp (-2 * u)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (s := 2) (p := 1) (b := 2)
      (by norm_num) (by norm_num) (by norm_num)
  have hm : Measurable (fun z : ℝ × ℝ => loss a z.1 z.2) := by unfold loss profile; fun_prop
  apply (hi.mul_const (K * J)).mono' (by
    unfold radialLoss
    apply Measurable.aestronglyMeasurable
    exact (measurable_id.pow_const 2).mul hm.stronglyMeasurable.integral_prod_right'.measurable)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
  have hb := integral_mono_ae (loss_integrable ha hu)
    (((integrable_inv_one_add_sq.integrableOn (s := Ioi 0)).const_mul K).mul_const (exp (-2 * u)))
    (Filter.Eventually.of_forall fun w => (loss_bounds ha hu w).2)
  rw [integral_mul_const, integral_const_mul] at hb
  have hp := positive_integral (loss_integrable ha hu) (fun w _ => (loss_bounds ha hu w).1)
  unfold radialLoss
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hp.le)]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (sq_nonneg u)
    _ = _ := by dsimp [J]; ring

/-- Signed energy scaling for the neutral Dirac response, with a strictly positive coefficient. -/
theorem grapheneEnergy_law {g v ℏ : ℝ} (hg : 0 < g) (hv : 0 < v) (hh : 0 < ℏ) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 0 < D →
      sheetReflectionEnergy (grapheneReflection g v) (grapheneReflection g v) ℏ D = -C / D ^ 3 := by
  let a := g / v
  have ha : 0 < a := div_pos hg hv
  have hpos := positive_integral (radial_integrable ha) (fun u hu => mul_pos (sq_pos_of_pos hu)
    (positive_integral (loss_integrable ha hu) (fun w _ => (loss_bounds ha hu w).1)))
  refine ⟨ℏ / (4 * π ^ 2) * v * (∫ u in Ioi (0 : ℝ), radialLoss a u), by positivity, ?_⟩
  intro D hD
  let F (q ξ : ℝ) := log (1 - grapheneReflection g v q ξ * grapheneReflection g v q ξ *
    exp (-(2 * D * q)))
  have inner (q : ℝ) (hq : 0 < q) : (∫ ξ in Ioi (0 : ℝ), F q ξ) =
      -(v * q) * ∫ w in Ioi (0 : ℝ), loss a (D * q) w := by
    have sc := integral_comp_mul_left_Ioi' (F q) 0 (mul_pos hv hq)
    simp only [mul_zero, smul_eq_mul] at sc
    rw [← sc]
    have he (w : ℝ) : F q (v * q * w) = -loss a (D * q) w := by
      unfold F loss
      rw [graphene_scaled hg hv hq]
      dsimp [a]
      ring_nf
    simp only [he, integral_neg]
    ring
  unfold sheetReflectionEnergy
  change ℏ / (4 * π ^ 2) * (∫ q in Ioi (0 : ℝ), q * ∫ ξ in Ioi (0 : ℝ), F q ξ) = _
  have red : (∫ q in Ioi (0 : ℝ), q * ∫ ξ in Ioi (0 : ℝ), F q ξ) =
      ∫ q in Ioi (0 : ℝ), (-v / D ^ 2) * radialLoss a (D * q) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro q hq
    dsimp only
    rw [inner q hq]
    unfold radialLoss
    field_simp
  rw [red, integral_const_mul, integral_comp_mul_left_Ioi _ 0 hD, mul_zero, smul_eq_mul]
  ring

open Filter Topology

-- Dividing out the small coupling a² leaves a finite frequency integral.
private noncomputable def frequencyFactor (a u : ℝ) :=
  ∫ w in Ioi (0 : ℝ), loss a u w / a ^ 2

private lemma factor_bound {a M u : ℝ} (ha : 0 < a) (haM : a ≤ M) (hu : 0 < u) (w : ℝ) :
    ‖loss a u w / a ^ 2‖ ≤ (1 + M) * (1 + w^2)⁻¹ * exp (-2*u) := by
  obtain ⟨hp, hb⟩ := loss_bounds ha hu w
  have hr : 0 ≤ a / (a+1) := by positivity
  have hr1 : a / (a+1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have he : 1 / (1 - (a/(a+1))^2) ≤ 1 + M := by
    have hh : (a/(a+1))^2 ≤ a/(a+1) := by nlinarith [mul_nonneg hr (sub_nonneg.mpr hr1.le)]
    calc _ ≤ 1 / (1 - a/(a+1)) := div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)
         _ = 1 + a := by field_simp; ring
         _ ≤ _ := by linarith
  rw [norm_of_nonneg (div_nonneg hp.le (sq_nonneg _))]
  calc _ ≤ _ := div_le_div_of_nonneg_right hb (sq_nonneg _)
       _ = (1 / (1 - (a/(a+1))^2)) * (1+w^2)⁻¹ * exp (-2*u) := by field_simp
       _ ≤ _ := by gcongr

private lemma frequency_bound {a M u : ℝ} (ha : 0 < a) (haM : a ≤ M) (hu : 0 < u) :
    ‖frequencyFactor a u‖ ≤ (1 + M) * (π/2) * exp (-2*u) := by
  have h := norm_integral_le_of_norm_le
    (((integrable_inv_one_add_sq.integrableOn (s := Ioi 0)).const_mul (1+M)).mul_const (exp (-2*u)))
    (Eventually.of_forall (factor_bound ha haM hu))
  simpa [frequencyFactor, integral_mul_const, integral_const_mul, integral_Ioi_inv_one_add_sq]
    using h

private lemma frequency_limit {u : ℝ} (hu : 0 < u) :
    Tendsto (fun a => frequencyFactor a u) (𝓝[>] 0) (𝓝 (π/2 * exp (-2*u))) := by
  have hh : Tendsto (fun a => frequencyFactor a u) (𝓝[>] 0)
      (𝓝 (∫ w in Ioi (0:ℝ), (1+w^2)⁻¹ * exp (-2*u))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun w => (1+1)*(1+w^2)⁻¹ * exp (-2*u))
    · exact Eventually.of_forall fun _ => by
        apply Measurable.aestronglyMeasurable
        dsimp [loss, profile]; fun_prop
    · have hsmall := (nhdsWithin_le_nhds (s := Ioi 0)) (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
      filter_upwards [self_mem_nhdsWithin, hsmall]
        with a ha ha1 using Eventually.of_forall (factor_bound ha ha1.le hu)
    · exact ((integrable_inv_one_add_sq.integrableOn (s := Ioi 0)).const_mul (1+1)).mul_const _
    · apply Eventually.of_forall
      intro w
      let S := √(1+w^2)
      let x (a : ℝ) := profile a w ^ 2 * exp (-2*u)
      let B (a : ℝ) := ((a+S)^2)⁻¹ * exp (-2*u)
      have hs : 0 < S := by dsimp [S]; positivity
      have hB : Tendsto B (𝓝[>] 0) (𝓝 ((1+w^2)⁻¹ * exp (-2*u))) := by
        have hc : ContinuousAt B 0 := by unfold B; fun_prop (disch := positivity)
        have he : B 0 = (1+w^2)⁻¹ * exp (-2*u) := by
          dsimp [B,S]; rw [zero_add, sq_sqrt (by positivity)]
        simpa only [he] using (hc.continuousWithinAt (s := Ioi 0)).tendsto
      have hx : Tendsto x (𝓝[>] 0) (𝓝 0) := by
        have hc : ContinuousAt x 0 := by dsimp [x, profile]; fun_prop (disch := positivity)
        have he : x 0 = 0 := by simp [x, profile]
        simpa only [he] using (hc.continuousWithinAt (s := Ioi 0)).tendsto
      have hi := hB.div (tendsto_const_nhds.sub hx) (by norm_num : (1:ℝ)-0 ≠ 0)
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hB
        (by simpa [Pi.div_def, Pi.sub_def] using hi)
      all_goals
        filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
        have he : x a = a^2 * B a := by dsimp [x, B, S, profile]; rw [div_pow]; ring
        have hr : profile a w < 1 := (div_lt_one (by change 0 < a+S; positivity)).2
          (by change a < a+S; linarith)
        have hr0 : 0 ≤ profile a w := by unfold profile; positivity
        have hx1 : x a < 1 := (mul_le_of_le_one_right (sq_nonneg _) (exp_le_one_iff.mpr
          (by linarith))).trans_lt (by
            nlinarith [mul_pos (sub_pos.mpr hr) (by linarith : 0 < 1+profile a w)])
      · change B a ≤ -log (1 - x a) / a^2
        apply (le_div_iff₀ (sq_pos_of_pos ha)).2
        nlinarith [log_le_sub_one_of_pos (sub_pos.mpr hx1)]
      · change -log (1 - x a) / a^2 ≤ B a / (1 - x a)
        apply (div_le_div_iff₀ (sq_pos_of_pos ha) (sub_pos.mpr hx1)).2
        have hh := one_sub_inv_le_log_of_pos (sub_pos.mpr hx1)
        have ht := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hx1.le)
        rw [sub_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hx1.ne')] at ht
        nlinarith
  simpa [integral_mul_const, integral_Ioi_inv_one_add_sq] using hh

private noncomputable def line (g V D q ξ : ℝ) :=
  q * log (1 - grapheneReflection g V q ξ ^ 2 * exp (-(2*D*q)))

private lemma line_scaled {g V D q : ℝ} (hg : 0 < g) (hV : 0 < V) (hq : 0 < q) (w : ℝ) :
    line g V D q (V*q*w) = -q * loss (g/V) (D*q) w := by
  dsimp [line, loss]
  rw [graphene_scaled hg hV hq]
  ring_nf

private lemma line_integrable {g V D q : ℝ} (hg : 0 < g) (hV : 0 < V) (hD : 0 < D)
    (hq : 0 < q) : IntegrableOn (line g V D q) (Ioi 0) := by
  have hh := integrableOn_Ioi_comp_mul_left_iff (line g V D q) 0 (mul_pos hV hq)
  rw [mul_zero] at hh
  apply hh.mp
  simp_rw [line_scaled hg hV hq]
  exact (loss_integrable (div_pos hg hV) (mul_pos hD hq)).const_mul _

private lemma line_integral {g V D q : ℝ} (hg : 0 < g) (hV : 0 < V) (hq : 0 < q) :
    (∫ ξ in Ioi 0, line g V D q ξ) = -(q^2 * (g^2/V)) * frequencyFactor (g/V) (D*q) := by
  have hh := integral_comp_mul_left_Ioi' (line g V D q) 0 (mul_pos hV hq)
  simp only [mul_zero, smul_eq_mul, line_scaled hg hV hq, integral_const_mul] at hh
  rw [← hh]
  dsimp [frequencyFactor]
  rw [integral_div]
  field_simp

private lemma line_nonpos {g V D q : ℝ} (hg : 0 < g) (hV : 0 < V) (hD : 0 < D)
    (hq : 0 < q) (ξ : ℝ) : line g V D q ξ ≤ 0 := by
  let w := ξ / (V*q)
  have he : V*q*w = ξ := by dsimp [w]; field_simp
  rw [← he, line_scaled hg hV hq]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
    (loss_bounds (div_pos hg hV) (mul_pos hD hq) w).1.le

/-- Absolute integrability of the running-velocity energy density on the momentum–frequency
quadrant, for a measurable velocity bounded away from zero at positive momenta. -/
theorem integrable_runningGraphene {v : ℝ → ℝ} (hv : Measurable v) {g m D : ℝ}
    (hg : 0 < g) (hm : 0 < m) (hvmin : ∀ q > 0, m ≤ v q) (hD : 0 < D) :
    Integrable (fun z : ℝ × ℝ => z.1 * log (1 - grapheneReflection g (v z.1) z.1 z.2 ^ 2 *
      exp (-(2*D*z.1)))) ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F (z : ℝ × ℝ) := line g (v z.1) D z.1 z.2
  have hF : Measurable F := by dsimp [F, line, grapheneReflection, sheetScreen]; fun_prop
  change Integrable F (μ.prod μ)
  apply (integrable_prod_iff hF.aestronglyMeasurable).2
  constructor
  · change ∀ᵐ q ∂volume.restrict (Ioi (0:ℝ)), IntegrableOn (line g (v q) D q) (Ioi 0)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with q hq
    exact line_integrable hg (hm.trans_le (hvmin q hq)) hD hq
  · have hi : IntegrableOn (fun q : ℝ => q^2 * exp (-(2*D)*q)) (Ioi 0) := by
      simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (s := 2) (p := 1) (b := 2*D)
        (by norm_num) (by norm_num) (by positivity)
    apply (hi.mul_const ((g^2/m)*((1+g/m)*(π/2)))).mono'
      (hF.norm.stronglyMeasurable.integral_prod_right' (ν := μ)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with q hq
    have hV := hm.trans_le (hvmin q hq)
    have hgm := div_le_div_of_nonneg_left hg.le hm (hvmin q hq)
    have hb := frequency_bound (div_pos hg hV) hgm (mul_pos hD hq)
    have he (ξ : ℝ) : ‖F (q, ξ)‖ = -line g (v q) D q ξ :=
      Real.norm_of_nonpos (line_nonpos hg hV hD hq ξ)
    simp only [he, integral_neg, norm_neg, μ, line_integral hg hV hq, norm_mul,
      norm_of_nonneg (mul_nonneg (sq_nonneg q) (div_nonneg (sq_nonneg g) hV.le))]
    calc _ ≤ (q^2 * (g^2/m)) * ((1+g/m)*(π/2)*exp (-2*(D*q))) :=
           mul_le_mul (mul_le_mul_of_nonneg_left
             (div_le_div_of_nonneg_left (sq_nonneg g) hm (hvmin q hq)) (sq_nonneg q))
             hb (norm_nonneg _) (by positivity)
         _ = _ := by ring_nf

private lemma log_scale {D D₀ u : ℝ} (hd : 0 < D) (h₀ : 0 < D₀) (hu : 0 < u) :
    log (D/D₀) = log (1/((u/D)*D₀)) + log u := by
  rw [log_div hd.ne' h₀.ne', one_div, log_inv, log_mul (div_pos hu hd).ne' h₀.ne',
    log_div hu.ne' hd.ne']
  ring

private lemma velocity_bounds {v : ℝ → ℝ} {κ D₀ m : ℝ} (hk : 0 < κ) (h₀ : 0 < D₀)
    (hm : 0 < m) (hvmin : ∀ q > 0, m ≤ v q)
    (hvlog : Tendsto (fun q => v q / log (1 / (q * D₀))) (𝓝[>] 0) (𝓝 κ)) :
    ∃ C > 0, ∀ D > D₀, ∀ u > 0, log (D/D₀) / v (u/D) ≤ C + u/m := by
  have hi : Tendsto (fun q => log (1 / (q * D₀)) / v q) (𝓝[>] 0) (𝓝 κ⁻¹) := by
    simpa using hvlog.inv₀ hk.ne'
  obtain ⟨δ, hδ, he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hi.eventually_lt_const (show κ⁻¹ < κ⁻¹ + 1 by linarith))
  let M := max 0 (log (1/(δ*D₀)))
  let C := κ⁻¹ + 1 + M/m
  have hM : 0 ≤ M := le_max_left _ _
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro D hD u hu
  let q := u/D
  have hp := h₀.trans hD
  have hq : 0 < q := div_pos hu hp
  have hV := hm.trans_le (hvmin q hq)
  have hc : log (1 / (q * D₀)) / v q ≤ C := by
    by_cases h : q < δ
    · have hsmall : log (1 / (q * D₀)) / v q < κ⁻¹ + 1 := he ⟨hq,h⟩
      dsimp [C]; linarith [div_nonneg hM hm.le]
    · have hb := log_le_log (one_div_pos.mpr (mul_pos hq h₀))
          (one_div_le_one_div_of_le (mul_pos hδ h₀)
            (mul_le_mul_of_nonneg_right (le_of_not_gt h) h₀.le))
      calc _ ≤ M / v q := div_le_div_of_nonneg_right (hb.trans (le_max_right _ _)) hV.le
           _ ≤ M/m := div_le_div_of_nonneg_left hM hm (hvmin q hq)
           _ ≤ C := by dsimp [C]; linarith [inv_pos.mpr hk]
  rw [log_scale hp h₀ hu, add_div]
  exact add_le_add hc ((div_le_div_of_nonneg_right (log_le_self hu.le) hV.le).trans
    (div_le_div_of_nonneg_left hu.le hm (hvmin q hq)))

private lemma velocity_limits {v : ℝ → ℝ} {κ D₀ u : ℝ} (hk : 0 < κ) (h₀ : 0 < D₀)
    (hu : 0 < u) (hvlog : Tendsto (fun q => v q / log (1 / (q * D₀))) (𝓝[>] 0) (𝓝 κ)) :
    Tendsto (fun D => (v (u/D))⁻¹) atTop (𝓝 0) ∧
    Tendsto (fun D => log (D/D₀) / v (u/D)) atTop (𝓝 κ⁻¹) := by
  let B (D : ℝ) := log (1/((u/D)*D₀))
  have hq : Tendsto (fun D : ℝ => u/D) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_id.const_div_atTop u, (eventually_gt_atTop (0:ℝ)).mono fun _ h => div_pos hu h⟩
  have hn : Tendsto (fun D => B D / v (u/D)) atTop (𝓝 κ⁻¹) := by
    simpa [B, Function.comp_def] using (hvlog.comp hq).inv₀ hk.ne'
  have hL := tendsto_log_atTop.comp (tendsto_id.atTop_div_const h₀)
  have hB : Tendsto B atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [hL.eventually_ge_atTop (b + log u), eventually_gt_atTop (0:ℝ)] with D hb hd
    change b + log u ≤ log (D/D₀) at hb
    dsimp [B]; linarith [log_scale hd h₀ hu]
  have hi : Tendsto (fun D => (v (u/D))⁻¹) atTop (𝓝 0) := by
    apply (show Tendsto (fun D => (B D / v (u/D)) * (B D)⁻¹) atTop (𝓝 0) by
      simpa using hn.mul (tendsto_inv_atTop_zero.comp hB)).congr'
    filter_upwards [hB.eventually_gt_atTop 0] with D h
    field_simp
  refine ⟨hi, ?_⟩
  apply (show Tendsto (fun D => B D / v (u/D) + log u * (v (u/D))⁻¹) atTop (𝓝 κ⁻¹) by
    simpa using hn.add (hi.const_mul (log u))).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with D hd
  rw [log_scale hd h₀ hu, add_div]
  rfl

private noncomputable def runningRadial (v : ℝ → ℝ) (g D₀ D u : ℝ) :=
  u^2 * g^2 * (log (D/D₀) / v (u/D)) * frequencyFactor (g / v (u/D)) u

private lemma scaled_energy {v : ℝ → ℝ} {D D₀ g : ℝ} (hg : 0 < g) (hd : 0 < D)
    (hv : ∀ q > 0, 0 < v q) (ℏ : ℝ) :
    let r := fun q => grapheneReflection g (v q) q;
    -D^3 * log (D/D₀) * sheetReflectionEnergy r r ℏ D =
      ℏ/(4*π^2) * ∫ u in Ioi 0, runningRadial v g D₀ D u := by
  let f (q : ℝ) := ∫ ξ in Ioi 0, line g (v q) D q ξ
  have he : sheetReflectionEnergy (fun q => grapheneReflection g (v q) q)
      (fun q => grapheneReflection g (v q) q) ℏ D = ℏ/(4*π^2) * ∫ q in Ioi 0, f q := by
    simp only [sheetReflectionEnergy, f, line, sq, integral_const_mul]
  dsimp only
  rw [he]
  have hsc := integral_comp_mul_left_Ioi' f 0 (inv_pos.mpr hd)
  simp only [mul_zero, smul_eq_mul] at hsc
  rw [← hsc]
  have hh : (∫ u in Ioi 0, runningRadial v g D₀ D u) =
      ∫ u in Ioi 0, (-(D^2)*log (D/D₀))*f (D⁻¹*u) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    have hq := mul_pos (inv_pos.mpr hd) hu
    dsimp only [runningRadial, f]
    rw [line_integral hg (hv _ hq) hq, show D*(D⁻¹*u) = u by field_simp,
      show D⁻¹*u = u/D by ring]
    field_simp
  rw [hh, integral_const_mul]
  field_simp

/-- Two identical neutral sheets with logarithmically growing Dirac velocity have energy
per area asymptotic to `-ℏ g² / (32 π κ D³ log(D/D₀))`. The velocity law is an input. -/
theorem tendsto_runningGrapheneEnergy {v : ℝ → ℝ} (hv : Measurable v) {κ D₀ m g ℏ : ℝ}
    (hk : 0 < κ) (h₀ : 0 < D₀) (hm : 0 < m) (hg : 0 < g) (_hh : 0 < ℏ)
    (hvmin : ∀ q > 0, m ≤ v q)
    (hvlog : Tendsto (fun q => v q / log (1 / (q * D₀))) (𝓝[>] 0) (𝓝 κ)) :
    let r := fun q => grapheneReflection g (v q) q
    Tendsto (fun D => -D^3 * log (D/D₀) * sheetReflectionEnergy r r ℏ D) atTop
      (𝓝 (ℏ*g^2/(32*π*κ))) := by
  obtain ⟨C,hC,hbound⟩ := velocity_bounds hk h₀ hm hvmin hvlog
  let K := g^2 * ((1+g/m)*(π/2))
  let major (u : ℝ) := (u^2 * exp (-2*u) * C + u^3 * exp (-2*u) / m) * K
  have h : Tendsto (fun D => ∫ u in Ioi 0, runningRadial v g D₀ D u) atTop
      (𝓝 (∫ u in Ioi (0:ℝ), (u^2 * exp (-2*u)) * (g^2 * κ⁻¹ * (π/2)))) := by
    apply tendsto_integral_filter_of_dominated_convergence major
    · apply Eventually.of_forall
      intro D
      have hf : Measurable (fun z : ℝ × ℝ =>
          loss (g/v (z.1/D)) z.1 z.2 / (g/v (z.1/D))^2) := by
        dsimp [loss, profile]; fun_prop
      have hi := hf.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi 0))
      apply Measurable.aestronglyMeasurable
      apply Measurable.mul _ hi.measurable
      fun_prop
    · filter_upwards [eventually_gt_atTop D₀] with D hd
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hu
      have hq := div_pos hu0 (h₀.trans hd)
      have hV := hm.trans_le (hvmin _ hq)
      have hf := frequency_bound (div_pos hg hV)
        (div_le_div_of_nonneg_left hg.le hm (hvmin _ hq)) hu
      have hl := log_pos ((one_lt_div h₀).2 hd)
      dsimp only [runningRadial]
      rw [norm_mul, norm_of_nonneg (by positivity : 0 ≤ u^2*g^2*(log (D/D₀)/v (u/D)))]
      calc _ ≤ (u^2*g^2*(C+u/m)) * ((1+g/m)*(π/2)*exp (-2*u)) := by
                 apply mul_le_mul _ hf (norm_nonneg _) (by positivity)
                 exact mul_le_mul_of_nonneg_left (hbound D hd u hu) (by positivity)
           _ = _ := by dsimp [major,K]; ring
    · have h2 : IntegrableOn (fun u : ℝ => u^2 * exp (-2*u)) (Ioi 0) := by
        simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (s := 2) (p := 1) (b := 2)
          (by norm_num) (by norm_num) (by norm_num)
      have h3 : IntegrableOn (fun u : ℝ => u^3 * exp (-2*u)) (Ioi 0) := by
        simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (s := 3) (p := 1) (b := 2)
          (by norm_num) (by norm_num) (by norm_num)
      exact (((h2.mul_const C).add (h3.div_const m)).mul_const K)
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
      obtain ⟨hi,hl⟩ := velocity_limits hk h₀ hu hvlog
      have ha : Tendsto (fun D => g/v (u/D)) atTop (𝓝[>] 0) := by
        apply tendsto_nhdsWithin_iff.mpr
        refine ⟨by simpa [div_eq_mul_inv] using hi.const_mul g, ?_⟩
        filter_upwards [eventually_gt_atTop (0:ℝ)] with D hd using
          div_pos hg (hm.trans_le (hvmin _ (div_pos hu hd)))
      have hf := (frequency_limit hu).comp ha
      have he := (hl.const_mul (u^2*g^2)).mul hf
      rw [show (u^2*g^2*κ⁻¹)*(π/2*exp (-2*u)) = (u^2*exp (-2*u))*(g^2*κ⁻¹*(π/2)) by ring] at he
      exact he
  have hint : (∫ u in Ioi (0:ℝ), u^2 * exp (-2*u)) = 1/4 := by
    have hi := integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (r := 2) (by norm_num) (by norm_num)
    have hG := Gamma_nat_eq_factorial 2
    norm_num at hG
    norm_num [hG, neg_mul] at hi ⊢
    exact hi
  rw [integral_mul_const, hint] at h
  have hh := h.const_mul (ℏ/(4*π^2))
  rw [show ℏ/(4*π^2) * (1/4 * (g^2 * κ⁻¹ * (π/2))) = ℏ*g^2/(32*π*κ) by
    field_simp; ring] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with D hd using
    (scaled_energy (D₀ := D₀) hg hd (fun q hq => hm.trans_le (hvmin q hq)) ℏ).symm

end QM.Dispersion
