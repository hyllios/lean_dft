/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Integral representation of the order-zero Macdonald function

## Main results

Small-argument logarithmic growth and the first radial moment of the square.
-/

open Filter MeasureTheory Set Topology

namespace Real

/-- Order-zero modified Bessel function of the second kind on the positive half-line. -/
noncomputable def macdonaldZero (x : ℝ) := ∫ t in Ioi (0 : ℝ), exp (-x * cosh t)

theorem measurable_macdonaldZero : Measurable macdonaldZero := by
  have h : Measurable (fun z : ℝ × ℝ => exp (-z.1 * cosh z.2)) := by fun_prop
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi 0))).measurable

private lemma cosh_quad (t : ℝ) : 1 + t^2/2 ≤ cosh t := by
  have h := self_le_sinh_iff.mpr (abs_nonneg (t/2))
  have hs := pow_le_pow_left₀ (abs_nonneg (t/2)) h 2
  rw [sq_abs] at hs
  have hh := cosh_two_mul (|t/2|)
  rw [cosh_sq, show 2 * |t/2| = |2*(t/2)| by rw [abs_mul]; norm_num, cosh_abs] at hh
  rw [show 2 * (t/2) = t by ring] at hh
  linarith

private lemma gaussian_bound {x : ℝ} (hx : 0 < x) (t : ℝ) :
    exp (-x * cosh t) ≤ exp (-x) * exp (-(x/2) * t^2) := by
  rw [← exp_add, exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left (cosh_quad t) hx.le]

private lemma kernel_int {x : ℝ} (hx : 0 < x) : Integrable (fun t => exp (-x * cosh t)) := by
  apply ((integrable_exp_neg_mul_sq (half_pos hx)).const_mul (exp (-x))).mono' (by fun_prop)
  exact Eventually.of_forall fun t => (norm_of_nonneg (exp_pos _).le).le.trans (gaussian_bound hx t)

theorem macdonaldZero_pos {x : ℝ} (hx : 0 < x) : 0 < macdonaldZero x := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae _ (kernel_int hx).integrableOn).2
  · simp [Function.support, exp_ne_zero, volume_Ioi]
  · exact Eventually.of_forall fun _ => (exp_pos _).le

theorem macdonaldZero_antitone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    macdonaldZero y ≤ macdonaldZero x :=
  integral_mono (kernel_int (hx.trans_le hxy)).integrableOn (kernel_int hx).integrableOn
    (fun t => exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hxy (cosh_pos t).le]))

theorem macdonaldZero_sq_bound {x : ℝ} (hx : 0 < x) :
    x * macdonaldZero x ^ 2 ≤ π / 2 * exp (-2*x) := by
  have h := integral_mono (kernel_int hx).integrableOn
    (((integrable_exp_neg_mul_sq (half_pos hx)).const_mul (exp (-x))).integrableOn (s := Ioi 0))
    (gaussian_bound hx)
  rw [integral_const_mul, integral_gaussian_Ioi] at h
  have hs := pow_le_pow_left₀ (macdonaldZero_pos hx).le h 2
  rw [mul_pow, div_pow, sq_sqrt (by positivity)] at hs
  calc _ ≤ _ := mul_le_mul_of_nonneg_left hs hx.le
       _ = _ := by rw [← exp_nat_mul]; push_cast; field_simp

theorem macdonaldZero_log_lower {u L : ℝ} (hu : 0 < u) (hL : 0 < L) :
    L * exp (-u) ≤ macdonaldZero (u * exp (-L)) := by
  let f (t : ℝ) := exp (-(u * exp (-L)) * cosh t)
  have hi := kernel_int (mul_pos hu (exp_pos (-L)))
  have hb : ∫ t in Ioc (0:ℝ) L, exp (-u) ≤ ∫ t in Ioc (0:ℝ) L, f t := by
    apply integral_mono_ae (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hi.integrableOn
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    apply exp_le_exp.mpr
    have hc : cosh t ≤ exp L := by
      rw [cosh_eq]; linarith [exp_le_exp.mpr ht.2, exp_le_exp.mpr (show -t ≤ L by linarith [ht.1])]
    have hh := mul_le_mul_of_nonneg_left hc (mul_pos hu (exp_pos (-L))).le
    rw [show u * exp (-L) * exp L = u by rw [mul_assoc, ← exp_add]; simp] at hh
    linarith
  simp [hL.le] at hb
  exact hb.trans (setIntegral_mono_set hi.integrableOn
    (Eventually.of_forall fun t => (exp_pos _).le)
    (ae_of_all _ fun _ ht => ht.1))

/-- The logarithmic singularity has coefficient one for every fixed positive scale. -/
theorem tendsto_macdonaldZero_log {u : ℝ} (hu : 0 < u) :
    Tendsto (fun L => macdonaldZero (u * exp (-L)) / L) atTop (𝓝 1) := by
  let f (L s : ℝ) := exp (-(u/2) * (exp ((s-1)*L) + exp ((-s-1)*L)))
  have he (L s : ℝ) : f L s = exp (-(u * exp (-L)) * cosh (L*s)) := by
    unfold f
    rw [cosh_eq, show (s-1)*L = -L + L*s by ring, show (-s-1)*L = -L + -(L*s) by ring,
      exp_add, exp_add]
    ring_nf
  have H : Tendsto (fun L => ∫ s in Ioi (0:ℝ), f L s) atTop
      (𝓝 (∫ s in Ioi (0:ℝ), (Ioo (0:ℝ) 1).indicator (fun _ => (1:ℝ)) s)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun s => exp (u/2) * exp (-(u/2)*s))
    · exact Eventually.of_forall fun _ => by dsimp [f]; fun_prop
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
      filter_upwards with s
      unfold f
      rw [norm_of_nonneg (exp_pos _).le, ← exp_add, exp_le_exp]
      by_cases hs : s ≤ 1
      · nlinarith [exp_pos ((s-1)*L), exp_pos ((-s-1)*L),
          mul_pos hu (add_pos (exp_pos ((s-1)*L)) (exp_pos ((-s-1)*L))),
          mul_nonneg hu.le (sub_nonneg.mpr hs)]
      · have hb := add_one_le_exp ((s-1)*L)
        have hc := mul_nonneg (show 0 ≤ s-1 by linarith) (sub_nonneg.mpr hL)
        nlinarith [mul_nonneg hu.le (show 0 ≤ exp ((s-1)*L) + exp ((-s-1)*L) - (s-1) by
          linarith [exp_pos ((-s-1)*L)])]
    · exact (integrableOn_exp_mul_Ioi (by linarith : -(u/2) < 0) 0).const_mul _
    · have hne : ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), s ≠ 1 :=
        ae_restrict_of_ae (by simp [ae_iff])
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi, hne] with s hs hne
      have hs' : 0 < s := hs
      rcases lt_or_gt_of_ne hne with h | h
      · rw [indicator_of_mem (show s ∈ Ioo (0:ℝ) 1 from ⟨hs', h⟩)]
        have decay (r : ℝ) (hr : r < 0) : Tendsto (fun L : ℝ => exp (r*L)) atTop (𝓝 0) :=
          tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hr)
        simpa [f] using (((decay _ (by linarith : s-1 < 0)).add
          (decay _ (by linarith : -s-1 < 0))).const_mul (-(u/2))).rexp
      · rw [indicator_of_notMem (show s ∉ Ioo (0:ℝ) 1 from fun hh => h.not_gt hh.2)]
        have ht := tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (show 0 < s-1 by linarith))
        have hh := ht.const_mul_atTop_of_neg (show -(u/2) < 0 by linarith)
        apply squeeze_zero (fun L => (exp_pos _).le) _ (tendsto_exp_atBot.comp hh)
        intro L
        apply exp_le_exp.mpr
        dsimp
        nlinarith [mul_pos hu (exp_pos ((-s-1)*L))]
  have hI : (∫ s in Ioi (0:ℝ), (Ioo (0:ℝ) 1).indicator (fun _ => (1:ℝ)) s) = 1 := by
    rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr Ioo_subset_Ioi_self]
    simp
  rw [hI] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  simp_rw [he]
  have hh := integral_comp_mul_left_Ioi (fun t => exp (-(u*exp (-L))*cosh t)) 0 hL
  simpa [macdonaldZero, smul_eq_mul, div_eq_inv_mul] using hh

private noncomputable def sechSq (t : ℝ) := (cosh t ^ 2)⁻¹

private lemma integral_sechSq : ∫ t, sechSq t = 2 := by
  let f (t : ℝ) := sinh t / cosh t
  have hd (t : ℝ) : HasDerivAt f (sechSq t) t := by
    convert (hasDerivAt_sinh t).div (hasDerivAt_cosh t) (cosh_pos t).ne' using 1
    unfold sechSq
    rw [← sq, ← sq, cosh_sq_sub_sinh_sq, one_div]
  have hl : Tendsto f atTop (𝓝 1) := by
    have hz := tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2:ℝ)<0))
    have hr := ((tendsto_const_nhds (x := (1:ℝ))).sub hz).div (tendsto_const_nhds.add hz)
      (by norm_num : (1:ℝ)+0 ≠ 0)
    have H : Tendsto (fun t : ℝ => (1 - exp (-2*t))/(1 + exp (-2*t))) atTop (𝓝 1) := by
      simpa [Pi.div_def, Pi.sub_def, Pi.add_def] using hr
    apply H.congr
    intro t
    dsimp [f]
    rw [sinh_eq, cosh_eq, show -2*t = -t + -t by ring, exp_add, exp_neg]
    field_simp
  have hh := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0) (fun t _ => hd t)
    (fun t _ => inv_nonneg.mpr (sq_nonneg _)) hl
  have he := integral_comp_abs (f := sechSq)
  simp only [sechSq, cosh_abs] at he hh ⊢
  rw [hh] at he
  simpa [f] using he

private lemma double_cosh_integral :
    (∫ t : ℝ, ∫ s : ℝ, ((cosh t + cosh s)^2)⁻¹) = 2 := by
  let H (t v : ℝ) := sechSq (v/2) * sechSq (t + v/2) / 4
  have row (v : ℝ) : (∫ t, H t v) = sechSq (v/2) / 2 := by
    simp [H, integral_div, integral_const_mul, integral_add_right_eq_self, integral_sechSq]
    ring
  have hc : Integrable sechSq := Integrable.of_integral_ne_zero (by rw [integral_sechSq]; norm_num)
  have hc' : Integrable (fun v : ℝ => sechSq (v/2)) := by
    simpa [div_eq_inv_mul] using
      (integrable_comp_mul_left_iff sechSq (by norm_num : (2:ℝ)⁻¹ ≠ 0)).2 hc
  have hi : Integrable (Function.uncurry H) (volume.prod volume) := by
    apply (integrable_prod_iff' (by dsimp [Function.uncurry, H, sechSq]; fun_prop)).2
    constructor
    · apply Eventually.of_forall
      intro v
      apply Integrable.of_integral_ne_zero
      change (∫ t, H t v) ≠ 0
      rw [row]
      dsimp [sechSq]; positivity
    · apply (hc'.div_const 2).congr
      filter_upwards with v
      change sechSq (v/2) / 2 = ∫ t, ‖H t v‖
      have hn (t : ℝ) : 0 ≤ H t v := by dsimp [H, sechSq]; positivity
      simp only [norm_of_nonneg (hn _), row]
  have inner (t : ℝ) : (∫ s : ℝ, ((cosh t + cosh s)^2)⁻¹) = ∫ v, H t v := by
    rw [← integral_add_right_eq_self (fun s => ((cosh t + cosh s)^2)⁻¹) t]
    apply integral_congr_ae
    filter_upwards with v
    have hs : cosh t + cosh (v+t) = 2 * cosh (v/2) * cosh (t+v/2) := by
      have hsum := cosh_add (t+v/2) (v/2)
      have hdif := cosh_sub (t+v/2) (v/2)
      rw [show (t+v/2)+v/2 = v+t by ring] at hsum
      rw [show (t+v/2)-v/2 = t by ring] at hdif
      linarith
    simp only [hs, H, sechSq, mul_pow, mul_inv_rev]
    ring
  simp_rw [inner]
  rw [integral_integral_swap hi]
  simp_rw [row, integral_div]
  have hh := Measure.integral_comp_mul_left sechSq ((2:ℝ)⁻¹)
  simpa [div_eq_inv_mul, integral_sechSq, smul_eq_mul] using
    congrArg (fun x : ℝ => x / 2) hh

/-- First radial moment fixing the coupled-wire coefficient. -/
theorem integral_mul_macdonaldZero_sq :
    (∫ u in Ioi (0:ℝ), u * macdonaldZero u ^ 2) = 1/2 := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F (u : ℝ) (z : ℝ × ℝ) := u * (exp (-u*cosh z.1) * exp (-u*cosh z.2))
  have outer (u : ℝ) : (∫ z, F u z ∂volume.prod volume) = 4 * (u * macdonaldZero u ^ 2) := by
    have he := integral_comp_abs (f := fun t => exp (-u*cosh t))
    simp only [cosh_abs] at he
    dsimp [F, macdonaldZero]
    rw [integral_const_mul,
      integral_prod_mul (fun t => exp (-u*cosh t)) (fun t => exp (-u*cosh t)), he]
    ring
  have hi : Integrable (Function.uncurry F) (μ.prod (volume.prod volume)) := by
    apply (integrable_prod_iff (by dsimp [Function.uncurry, F]; fun_prop)).2
    constructor
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
      exact ((kernel_int hu).mul_prod (kernel_int hu)).const_mul u
    · have hmeas : Measurable (fun z : ℝ × (ℝ × ℝ) => ‖F z.1 z.2‖) := by
        dsimp [F]; fun_prop
      have hrow := hmeas.stronglyMeasurable.integral_prod_right' (ν := volume.prod volume)
      apply ((integrableOn_exp_mul_Ioi (by norm_num : (-2:ℝ)<0) 0).const_mul (4*(π/2))).mono'
        hrow.aestronglyMeasurable
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
      have hn (z) : 0 ≤ F u z := mul_nonneg hu.le (by positivity)
      change ‖∫ z, ‖F u z‖ ∂volume.prod volume‖ ≤ _
      simp only [norm_of_nonneg (hn _), outer, norm_of_nonneg (show 0 ≤ 4*(u*macdonaldZero u^2) by
        exact mul_nonneg (by norm_num) (mul_nonneg hu.le (sq_nonneg _)))]
      linarith [macdonaldZero_sq_bound hu]
  have inner (z : ℝ × ℝ) : (∫ u, F u z ∂μ) = ((cosh z.1 + cosh z.2)^2)⁻¹ := by
    have hc := add_pos (cosh_pos z.1) (cosh_pos z.2)
    have h := integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) hc
    have hg := Gamma_nat_eq_factorial 1
    norm_num at hg
    norm_num [hg] at h
    dsimp [μ, F]
    simp_rw [← exp_add, show ∀ u : ℝ, -u*cosh z.1 + -u*cosh z.2 = -((cosh z.1 + cosh z.2)*u)
      by intro u; ring]
    simpa [inv_pow, one_div] using h
  have hf := integral_integral_swap hi
  simp_rw [outer, inner] at hf
  have hG := hi.integral_prod_right
  change Integrable (fun z => ∫ u, F u z ∂μ) (volume.prod volume) at hG
  simp_rw [inner] at hG
  rw [integral_prod _ hG] at hf
  change (∫ u, 4 * (u * macdonaldZero u ^ 2) ∂μ) = (∫ t : ℝ, ∫ s : ℝ, ((cosh t + cosh s)^2)⁻¹) at hf
  rw [integral_const_mul, double_cosh_integral] at hf
  dsimp [μ] at hf
  linarith

end Real
