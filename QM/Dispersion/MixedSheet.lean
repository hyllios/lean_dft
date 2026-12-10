/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Dispersion.GrapheneReflection
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Logarithmic dispersion energy for a metal facing neutral graphene

## Main results

The frequency window between the Dirac and Stern scales gives a logarithmic
factor multiplying the inverse cube of the separation.
-/

open Real Set Filter MeasureTheory Topology

namespace QM.Dispersion

private noncomputable def dirac (g v t : ℝ) := g / (g + √(v ^ 2 + t ^ 2))

private lemma dirac_scaled {g v q : ℝ} (hg : 0 < g) (hv : 0 < v) (hq : 0 < q) (t : ℝ) :
    grapheneReflection g v q (q * t) = dirac g v t := by
  unfold grapheneReflection sheetScreen dirac
  rw [show (v * q) ^ 2 + (q * t) ^ 2 = q ^ 2 * (v ^ 2 + t ^ 2) by ring,
    sqrt_mul (sq_nonneg _), sqrt_sq hq.le]
  have hs : 0 < √(v ^ 2 + t ^ 2) := by positivity
  field_simp
  ring

private lemma dirac_bounds {g v : ℝ} (hg : 0 < g) (hv : 0 < v) (t : ℝ) :
    0 < dirac g v t ∧ dirac g v t ≤ g / (g + v) ∧ t * dirac g v t ≤ g := by
  have hs : v ≤ √(v ^ 2 + t ^ 2) := le_sqrt_of_sq_le (by linarith [sq_nonneg t])
  have ht : t ≤ √(v ^ 2 + t ^ 2) := le_sqrt_of_sq_le (by linarith [sq_nonneg v])
  unfold dirac
  refine ⟨by positivity, div_le_div_of_nonneg_left hg.le (by positivity) (by linarith), ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left ht hg.le, sq_nonneg g]

private lemma loss_ineq {x R : ℝ} (hx : 0 ≤ x) (hR : x ≤ R) (hr : R < 1) :
    x ≤ -log (1 - x) ∧ -log (1 - x) ≤ x / (1 - R) := by
  have h : 0 < 1 - x := by linarith
  refine ⟨by linarith [log_le_sub_one_of_pos h], ?_⟩
  calc -log (1 - x) ≤ (1 - x)⁻¹ - 1 := by linarith [one_sub_inv_le_log_of_pos h]
       _ = x / (1 - x) := by field_simp; ring
       _ ≤ _ := div_le_div_of_nonneg_left hx (by linarith) (by linarith)

private noncomputable def physical (g v D q ξ : ℝ) :=
  -log (1 - metalReflection q ξ * grapheneReflection g v q ξ * exp (-(2 * D * q)))

private lemma physical_bound {g v D q : ℝ} (hg : 0 < g) (hv : 0 < v) (hD : 0 < D)
    (hq : 0 < q) (ξ : ℝ) :
    ‖physical g v D q ξ‖ ≤ ((1 + (ξ / √q) ^ 2)⁻¹ * exp (-(2 * D * q))) *
      (1 - g / (g + v))⁻¹ := by
  let R := g / (g + v)
  have hr : R < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hg' := dirac_bounds hg hv (ξ / q)
  rw [← dirac_scaled hg hv hq, show q * (ξ / q) = ξ by field_simp] at hg'
  have hm := sternReflection_le hq.le (ξ / √q)
  change 0 < metalReflection q ξ ∧ metalReflection q ξ ≤ _ at hm
  have hm1 : metalReflection q ξ ≤ 1 := hm.2.trans ((div_le_one (by positivity)).2
    (by linarith [sq_nonneg (ξ / √q)]))
  let x := metalReflection q ξ * grapheneReflection g v q ξ * exp (-(2 * D * q))
  have hx : 0 ≤ x := mul_nonneg (mul_nonneg hm.1.le hg'.1.le) (exp_pos _).le
  have hxr : x ≤ R := (mul_le_of_le_one_right (mul_nonneg hm.1.le hg'.1.le)
    (exp_le_one_iff.mpr (by nlinarith [mul_pos (mul_pos (by norm_num : (0:ℝ)<2) hD) hq]))).trans
    ((mul_le_of_le_one_left hg'.1.le hm1).trans hg'.2.1)
  have hb := loss_ineq hx hxr hr
  change ‖-log (1 - x)‖ ≤ _
  rw [norm_of_nonneg (hx.trans hb.1)]
  apply hb.2.trans
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (by change 0 ≤ 1 - R; linarith))
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  simpa [one_div] using (mul_le_of_le_one_right hm.1.le (hg'.2.1.trans hr.le)).trans hm.2

/-- Absolute convergence on the positive momentum–frequency quadrant at every separation. -/
theorem integrable_mixedSheet {g v D : ℝ} (hg : 0 < g) (hv : 0 < v) (hD : 0 < D) :
    Integrable (fun z : ℝ × ℝ => z.1 * log (1 - metalReflection z.1 z.2 *
      grapheneReflection g v z.1 z.2 * exp (-(2 * D * z.1))))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  let K := (1 - g / (g + v))⁻¹
  let F (t : ℝ) := (1 + t ^ 2)⁻¹
  let B (q ξ : ℝ) := F ((√q)⁻¹ * ξ) * (q * exp (-(2 * D * q)) * K)
  have hK : 0 ≤ K := inv_nonneg.mpr (sub_nonneg.mpr ((div_le_one (by positivity)).2 (by linarith)))
  have hF : IntegrableOn F (Ioi 0) := integrable_inv_one_add_sq.integrableOn
  have hB : Integrable (fun z : ℝ × ℝ => B z.1 z.2)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    apply (integrable_prod_iff (by dsimp [B, F, K]; fun_prop)).2
    constructor
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with q hq
      have hp := inv_pos.mpr (sqrt_pos.mpr hq)
      exact ((integrableOn_Ioi_comp_mul_left_iff F 0 hp).2 (by simpa using hF)).mul_const _
    · have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (3/2 : ℝ)) (p := 1)
          (b := 2 * D) (by norm_num) (by norm_num) (by positivity)
      apply ((hi.mul_const K).mul_const (∫ t in Ioi 0, F t)).congr
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with q hq
      have hp := inv_pos.mpr (sqrt_pos.mpr hq)
      have hn (ξ : ℝ) : 0 ≤ B q ξ := by
        dsimp [B, F]
        exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg hq.le (exp_pos _).le) hK)
      simp only [norm_of_nonneg (hn _)]
      dsimp only [B]
      rw [integral_mul_const, integral_comp_mul_left_Ioi F 0 hp, mul_zero, inv_inv, smul_eq_mul]
      have he : q ^ (3 / 2 : ℝ) = q * √q := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hq, rpow_one, sqrt_eq_rpow]
      simp only [he, Real.rpow_one]
      ring_nf
  apply hB.mono' (by
    unfold metalReflection sternReflection sternCorrection grapheneReflection sheetScreen
    fun_prop)
  rw [Measure.ae_prod_iff_ae_ae (by
    apply measurableSet_le <;> dsimp [B, F, metalReflection, sternReflection, sternCorrection,
      grapheneReflection, sheetScreen] <;> fun_prop)]
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with q hq
  filter_upwards with ξ
  have hb := mul_le_mul_of_nonneg_left (physical_bound hg hv hD hq ξ) hq.le
  unfold physical at hb
  rw [norm_neg] at hb
  rw [norm_mul, norm_of_nonneg hq.le]
  convert hb using 1
  dsimp [B, F, K]
  ring_nf

-- With D=exp(2L), the logarithmic frequency coordinate is ξ/q=exp(sL).
private noncomputable def metal (u s L : ℝ) :=
  sternReflection (u * exp (-2 * L)) (√u * exp ((s - 1) * L))

private noncomputable def kernel (g v u s L : ℝ) :=
  exp (s * L) * -log (1 - metal u s L * dirac g v (exp (s * L)) * exp (-2 * u))

private lemma metal_bounds {u : ℝ} (hu : 0 < u) (s L : ℝ) :
    0 < metal u s L ∧ metal u s L ≤ 1 ∧ metal u s L ≤ (u * exp (2 * ((s - 1) * L)))⁻¹ := by
  obtain ⟨hp, hb⟩ := sternReflection_le (mul_nonneg hu.le (exp_pos (-2 * L)).le)
    (√u * exp ((s - 1) * L))
  rw [mul_pow, sq_sqrt hu.le, ← exp_nat_mul] at hb
  push_cast at hb
  refine ⟨hp, hb.trans ((div_le_one (by positivity)).2
    (le_add_of_nonneg_right (by positivity))), ?_⟩
  apply hb.trans
  rw [one_div]
  exact inv_anti₀ (by positivity) (by linarith)

private lemma kernel_bounds {g v u : ℝ} (hg : 0 < g) (hv : 0 < v) (hu : 0 < u) (s L : ℝ) :
    let t := exp (s * L)
    let x := metal u s L * dirac g v t * exp (-2 * u)
    t * x ≤ kernel g v u s L ∧ kernel g v u s L ≤ t * x / (1 - x) ∧
      kernel g v u s L ≤ t * x / (1 - g / (g + v)) := by
  dsimp only
  let t := exp (s * L)
  let x := metal u s L * dirac g v t * exp (-2 * u)
  have hm := metal_bounds hu s L
  have hd := dirac_bounds hg hv t
  have hx : 0 ≤ x := mul_nonneg (mul_nonneg hm.1.le hd.1.le) (exp_pos _).le
  have hr : g / (g + v) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hb : x ≤ g / (g + v) := (mul_le_of_le_one_right (mul_nonneg hm.1.le hd.1.le)
    (exp_le_one_iff.mpr (by linarith))).trans ((mul_le_of_le_one_left hd.1.le hm.2.1).trans hd.2.1)
  have ha := loss_ineq hx hb hr
  have hc := loss_ineq hx le_rfl (hb.trans_lt hr)
  unfold kernel
  change t * x ≤ t * -log (1 - x) ∧ t * -log (1 - x) ≤ t * x / (1 - x) ∧ _
  rw [mul_div_assoc t x, mul_div_assoc t _]
  exact ⟨mul_le_mul_of_nonneg_left ha.1 (exp_pos _).le,
    mul_le_mul_of_nonneg_left hc.2 (exp_pos _).le, mul_le_mul_of_nonneg_left ha.2 (exp_pos _).le⟩

private lemma exp_decay {s : ℝ} (hs : s < 0) :
    Tendsto (fun L : ℝ => exp (s * L)) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hs)

private lemma dirac_tail {g v : ℝ} (hg : 0 < g) (hv : 0 < v) :
    Tendsto (fun t => t * dirac g v t) atTop (𝓝 g) := by
  have hi := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have hh : Tendsto (fun t : ℝ => g * t⁻¹ + √((v * t⁻¹) ^ 2 + 1)) atTop (𝓝 1) := by
    simpa using (hi.const_mul g).add (((hi.const_mul v).pow 2 |>.add_const 1).sqrt)
  apply (show Tendsto (fun t : ℝ => g / (g * t⁻¹ + √((v * t⁻¹) ^ 2 + 1))) atTop (𝓝 g) by
    simpa [Pi.div_def] using (tendsto_const_nhds (x := g)).div hh one_ne_zero).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have he : (v * t⁻¹) ^ 2 + 1 = (t⁻¹) ^ 2 * (v ^ 2 + t ^ 2) := by field_simp
  rw [he, sqrt_mul (sq_nonneg _), sqrt_sq (inv_nonneg.mpr ht.le)]
  unfold dirac
  have hp : 0 < √(v ^ 2 + t ^ 2) := by positivity
  field_simp

private lemma metal_limit (u : ℝ) {s : ℝ} (hs : s < 1) :
    Tendsto (metal u s) atTop (𝓝 1) := by
  have hcorr : Continuous (fun z : ℝ × ℝ => sternCorrection z.1 z.2) := by
    unfold sternCorrection; fun_prop
  let y (z : ℝ × ℝ) := z.2^2 + sternCorrection z.1 z.2
  have hy : Continuous y := (continuous_snd.pow 2).add hcorr
  let den (z : ℝ × ℝ) := 2 + (z.1 + y z) + √(z.1 + y z) * √(y z)
  have hd : Continuous den := (continuous_const.add (continuous_fst.add hy)).add
    ((continuous_fst.add hy).sqrt.mul hy.sqrt)
  have hd0 : den (0,0) = 2 := by norm_num [den, y, sternCorrection]
  have hc : ContinuousAt (fun z : ℝ × ℝ => sternReflection z.1 z.2) (0, 0) := by
    change ContinuousAt (fun z => (2:ℝ) / den z) (0,0)
    exact continuousAt_const.div hd.continuousAt (show den (0,0) ≠ 0 by rw [hd0]; norm_num)
  have hq := (exp_decay (by norm_num : (-2 : ℝ) < 0)).const_mul u
  have hw := (exp_decay (by linarith : s - 1 < 0)).const_mul (√u)
  have hz : sternReflection 0 0 = 1 := by norm_num [sternReflection, sternCorrection]
  have hpair : Tendsto (fun L => (u * exp (-2*L), √u * exp ((s-1)*L))) atTop (𝓝 (0,0)) := by
    simpa only [mul_zero] using hq.prodMk_nhds hw
  have hcomp := hc.tendsto.comp hpair
  change Tendsto (fun L => sternReflection (u * exp (-2 * L)) (√u * exp ((s - 1) * L)))
    atTop (𝓝 (sternReflection 0 0)) at hcomp
  rwa [hz] at hcomp

private noncomputable def scale (g v u : ℝ) := exp (-2 * u) / (1 - g / (g + v))

private lemma scale_pos {g v : ℝ} (hg : 0 < g) (hv : 0 < v) (u : ℝ) : 0 < scale g v u :=
  div_pos (exp_pos _) (sub_pos.mpr ((div_lt_one (by positivity)).2 (by linarith)))

private lemma kernel_estimates {g v u : ℝ} (hg : 0 < g) (hv : 0 < v) (hu : 0 < u) (s L : ℝ) :
    0 ≤ kernel g v u s L ∧ kernel g v u s L ≤ exp (s * L) * scale g v u ∧
    kernel g v u s L ≤ g * scale g v u ∧
    kernel g v u s L ≤ (g * u⁻¹ * exp ((-2 * (s - 1)) * L)) * scale g v u := by
  let t := exp (s * L)
  have ht : 0 < t := exp_pos _
  have hd := dirac_bounds hg hv t
  have hm := metal_bounds hu s L
  have hb := kernel_bounds hg hv hu s L
  have hs := (scale_pos hg hv u).le
  have h : kernel g v u s L ≤ (t * dirac g v t * metal u s L) * scale g v u := by
    apply hb.2.2.trans_eq
    dsimp [t, scale]; ring
  have hd1 := hd.2.1.trans ((div_le_one (by positivity)).2 (by linarith))
  have hm' := hm.2.2
  rw [mul_inv_rev, ← exp_neg, show -(2 * ((s - 1) * L)) = (-2 * (s - 1)) * L by ring] at hm'
  refine ⟨le_trans (mul_nonneg ht.le (mul_nonneg (mul_nonneg hm.1.le hd.1.le) (exp_pos _).le)) hb.1,
    h.trans (mul_le_mul_of_nonneg_right ?_ hs), h.trans (mul_le_mul_of_nonneg_right ?_ hs),
    h.trans (mul_le_mul_of_nonneg_right ?_ hs)⟩
  · exact (mul_le_of_le_one_right (mul_nonneg ht.le hd.1.le) hm.2.1).trans
      (mul_le_of_le_one_right ht.le hd1)
  · exact (mul_le_of_le_one_right (mul_nonneg ht.le hd.1.le) hm.2.1).trans hd.2.2
  · calc _ ≤ g * (exp ((-2 * (s - 1)) * L) * u⁻¹) :=
           mul_le_mul hd.2.2 hm' hm.1.le hg.le
         _ = _ := by ring

private lemma kernel_limit {g v u s : ℝ} (hg : 0 < g) (hv : 0 < v) (hu : 0 < u)
    (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    Tendsto (kernel g v u s) atTop (𝓝 ((Ioo (0:ℝ) 1).indicator (fun _ => g * exp (-2*u)) s)) := by
  have he := kernel_estimates hg hv hu s
  rcases lt_or_gt_of_ne hs0 with hn | hp
  · rw [indicator_of_notMem (by exact fun h => (not_lt_of_ge hn.le) h.1)]
    exact squeeze_zero (fun L => (he L).1) (fun L => (he L).2.1)
      (by simpa using (exp_decay hn).mul_const (scale g v u))
  rcases lt_or_gt_of_ne hs1 with hm | hh
  · rw [indicator_of_mem (show s ∈ Ioo (0:ℝ) 1 from ⟨hp, hm⟩)]
    let t (L : ℝ) := exp (s * L)
    let X (L : ℝ) := metal u s L * dirac g v (t L) * exp (-2*u)
    have ht : Tendsto t atTop atTop := tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hp)
    have hd := (dirac_tail hg hv).comp ht
    have hm' := metal_limit u hm
    have htx : Tendsto (fun L => t L * X L) atTop (𝓝 (g * exp (-2*u))) := by
      have he := (hd.mul hm').mul_const (exp (-2*u))
      rw [mul_one] at he
      apply he.congr
      intro L
      change (t L * dirac g v (t L) * metal u s L) * _ = t L * X L
      unfold X; ring
    have hx : Tendsto X atTop (𝓝 0) := by
      convert htx.mul (tendsto_inv_atTop_zero.comp ht) using 1
      · ext L
        change X L = (t L * X L) * (t L)⁻¹
        field_simp [show t L ≠ 0 from exp_ne_zero _]
      · simp
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le htx _ (fun L => (kernel_bounds hg hv hu s L).1)
      (fun L => (kernel_bounds hg hv hu s L).2.1)
    change Tendsto (fun L => t L * X L / (1 - X L)) atTop (𝓝 (g * exp (-2*u)))
    simpa [Pi.div_def, Pi.sub_def] using
      htx.div (tendsto_const_nhds.sub hx) (by norm_num : (1:ℝ)-0 ≠ 0)
  · rw [indicator_of_notMem (by exact fun h => (not_lt_of_ge hh.le) h.2)]
    have htail := (exp_decay (by linarith : -2 * (s - 1) < 0)).const_mul (g*u⁻¹)
    exact squeeze_zero (fun L => (he L).1) (fun L => (he L).2.2.2)
      (by simpa using htail.mul_const (scale g v u))

private noncomputable def envelope (g v u : ℝ) :=
  (1 + g + g * u⁻¹) * exp 2 * scale g v u

private lemma dominated {g v u L : ℝ} (hg : 0 < g) (hv : 0 < v) (hu : 0 < u)
    (hL : 1 ≤ L) (s : ℝ) : ‖kernel g v u s L‖ ≤ exp (-|s|) * envelope g v u := by
  obtain ⟨hn, hlo, hmid, hhi⟩ := kernel_estimates hg hv hu s L
  rw [norm_of_nonneg hn]
  let A := 1 + g + g * u⁻¹
  have ha : 1 ≤ A := by dsimp [A]; linarith [mul_nonneg hg.le (inv_nonneg.mpr hu.le)]
  have hb : g ≤ A := by dsimp [A]; linarith [mul_nonneg hg.le (inv_nonneg.mpr hu.le)]
  have hc : g * u⁻¹ ≤ A := by dsimp [A]; linarith
  have hs := (scale_pos hg hv u).le
  have he (r : ℝ) : exp r * envelope g v u = (A * exp (2 + r)) * scale g v u := by
    unfold envelope A; rw [exp_add]; ring
  rw [he]
  by_cases h : s ≤ 0
  · rw [abs_of_nonpos h, neg_neg]
    apply hlo.trans (mul_le_mul_of_nonneg_right _ hs)
    exact (exp_le_exp.mpr (by nlinarith [mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr hL)] :
      s * L ≤ 2 + s)).trans (le_mul_of_one_le_left (exp_pos _).le ha)
  rw [abs_of_pos (lt_of_not_ge h)]
  by_cases h' : s ≤ 1
  · exact hmid.trans (mul_le_mul_of_nonneg_right (hb.trans (le_mul_of_one_le_right
      (zero_le_one.trans ha) (one_le_exp (by linarith)))) hs)
  · apply hhi.trans (mul_le_mul_of_nonneg_right _ hs)
    have ht := mul_nonneg (sub_nonneg.mpr hL) (show 0 ≤ s - 1 by linarith)
    exact mul_le_mul hc (exp_le_exp.mpr (by nlinarith)) (exp_pos _).le (zero_le_one.trans ha)

private lemma integrable_decay : Integrable (fun s : ℝ => exp (-|s|)) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ))]
  apply IntegrableOn.union
  · exact (integrableOn_exp_Iic 0).congr_fun
      (fun s hs => by simp [abs_of_nonpos (show s ≤ 0 from hs)]) measurableSet_Iic
  · exact (integrableOn_exp_neg_Ioi 0).congr_fun
      (fun s hs => by simp [abs_of_pos (show 0 < s from hs)]) measurableSet_Ioi

private lemma inner_limit {g v u : ℝ} (hg : 0 < g) (hv : 0 < v) (hu : 0 < u) :
    Tendsto (fun L => ∫ s, kernel g v u s L) atTop (𝓝 (g * exp (-2*u))) := by
  have h : Tendsto (fun L => ∫ s, kernel g v u s L) atTop
      (𝓝 (∫ s, (Ioo (0:ℝ) 1).indicator (fun _ => g * exp (-2*u)) s)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun s => exp (-|s|) * envelope g v u)
    · exact Eventually.of_forall fun L => by
        dsimp [kernel, metal, dirac, sternReflection, sternCorrection]; fun_prop
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL using
        Eventually.of_forall (dominated hg hv hu hL)
    · exact integrable_decay.mul_const _
    · filter_upwards [show ∀ᵐ s : ℝ, s ≠ 0 by simp [ae_iff],
        show ∀ᵐ s : ℝ, s ≠ 1 by simp [ae_iff]] with s h0 h1
      exact kernel_limit hg hv hu h0 h1
  simpa [integral_indicator measurableSet_Ioo, Real.volume_Ioo] using h

private noncomputable def radial (g v L u : ℝ) := u^2 * ∫ s, kernel g v u s L

private lemma radial_limit {g v : ℝ} (hg : 0 < g) (hv : 0 < v) :
    Tendsto (fun L => ∫ u in Ioi 0, radial g v L u) atTop (𝓝 (g / 4)) := by
  let J := ∫ s : ℝ, exp (-|s|)
  let B (u : ℝ) := u^2 * (J * envelope g v u)
  have h : Tendsto (fun L => ∫ u in Ioi 0, radial g v L u) atTop
      (𝓝 (∫ u in Ioi (0:ℝ), u^2 * (g * exp (-2*u)))) := by
    apply tendsto_integral_filter_of_dominated_convergence B
    · apply Eventually.of_forall
      intro L
      have hm : Measurable (fun z : ℝ × ℝ => kernel g v z.1 z.2 L) := by
        dsimp [kernel, metal, dirac, sternReflection, sternCorrection]; fun_prop
      have hi := hm.stronglyMeasurable.integral_prod_right' (ν := volume)
      exact ((measurable_id.pow_const 2).mul hi.measurable).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
      have hb := norm_integral_le_of_norm_le (integrable_decay.mul_const (envelope g v u))
        (Eventually.of_forall (dominated hg hv hu hL))
      rw [integral_mul_const] at hb
      unfold radial
      rw [norm_mul, norm_of_nonneg (sq_nonneg u)]
      exact mul_le_mul_of_nonneg_left hb (sq_nonneg u)
    · have h1 : IntegrableOn (fun u : ℝ => u * exp (-2*u)) (Ioi 0) := by
        simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (b := 2)
          (by norm_num) (by norm_num) (by norm_num)
      have h2 : IntegrableOn (fun u : ℝ => u^2 * exp (-2*u)) (Ioi 0) := by
        simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (s := 2) (p := 1) (b := 2)
          (by norm_num) (by norm_num) (by norm_num)
      apply ((((h2.mul_const (1+g)).add (h1.mul_const g)).mul_const
        (J * exp 2 / (1 - g / (g + v))))).congr
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
      dsimp [B, envelope, scale]
      field_simp [ne_of_gt (show 0 < u from hu)]
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
      exact (inner_limit hg hv hu).const_mul (u^2)
  have he : (∫ u in Ioi (0:ℝ), u^2 * exp (-2*u)) = 1/4 := by
    have hh := integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (r := 2) (by norm_num) (by norm_num)
    have hG := Gamma_nat_eq_factorial 2
    norm_num at hG
    norm_num [hG, neg_mul] at hh ⊢
    exact hh
  have he' : (∫ u in Ioi (0:ℝ), u^2 * (g * exp (-2*u))) = g/4 := by
    simp_rw [show ∀ u : ℝ, u^2 * (g * exp (-2*u)) = (u^2 * exp (-2*u)) * g by intro u; ring,
      integral_mul_const, he]
    ring
  rwa [he'] at h

private lemma inner_substitution {g v L u : ℝ} (hg : 0 < g) (hv : 0 < v)
    (hL : 0 < L) (hu : 0 < u) :
    let D := exp (2*L)
    let q := u / D
    (∫ ξ in Ioi 0, physical g v D q ξ) = q * L * ∫ s, kernel g v u s L := by
  let D := exp (2*L)
  let q := u / D
  have hq : 0 < q := div_pos hu (exp_pos _)
  let f (t : ℝ) := physical g v D q (q * t)
  let h (z : ℝ) := exp z * f (exp z)
  have hsc := integral_comp_mul_left_Ioi' (physical g v D q) 0 hq
  have hex := integral_comp_exp f
  have hmul := Measure.integral_comp_mul_left h L
  simp only [abs_of_pos (inv_pos.mpr hL), smul_eq_mul] at hmul
  have hq' : q = u * exp (-2*L) := by simp [q, D, neg_mul, exp_neg, div_eq_mul_inv]
  have hs : √q = √u * exp (-L) := by
    rw [hq', sqrt_mul hu.le, show -2*L = (-L)+(-L) by ring, exp_add,
      ← sq, sqrt_sq (exp_pos _).le]
  have hk (s : ℝ) : h (L * s) = kernel g v u s L := by
    dsimp [h, f, physical, kernel]
    rw [mul_comm L s, dirac_scaled hg hv hq]
    have hw : q * exp (s*L) / √q = √u * exp ((s-1)*L) := by
      rw [← sq_sqrt hq.le] at ⊢
      rw [show (√q ^ 2 * exp (s*L) / √(√q ^ 2)) = √q * exp (s*L) by
        rw [sqrt_sq (sqrt_nonneg _)]; field_simp [ne_of_gt (sqrt_pos.mpr hq)]]
      rw [hs, show (s-1)*L = -L + s*L by ring, exp_add]; ring
    have he : 2*D*q = 2*u := by dsimp [q,D]; field_simp
    unfold metalReflection metal
    rw [hw, he, hq']
    ring_nf
  simp only [hk] at hmul
  change (∫ ξ in Ioi 0, physical g v D q ξ) = _
  have ha : q * (∫ t in Ioi 0, f t) = ∫ ξ in Ioi 0, physical g v D q ξ := by
    simpa [f, smul_eq_mul] using hsc
  change (∫ z, h z) = ∫ t in Ioi 0, f t at hex
  change (∫ ξ in Ioi 0, physical g v D q ξ) = q * L * _
  rw [← ha, ← hex, hmul]
  field_simp

private lemma energy_substitution {g v L : ℝ} (hg : 0 < g) (hv : 0 < v) (hL : 0 < L)
    (ℏ : ℝ) : let D := exp (2*L)
    sheetReflectionEnergy metalReflection (grapheneReflection g v) ℏ D =
      -(ℏ / (4*π^2)) * (L / D^3) * ∫ u in Ioi 0, radial g v L u := by
  let D := exp (2*L)
  have hD : 0 < D := exp_pos _
  let f (q : ℝ) := q * ∫ ξ in Ioi 0, physical g v D q ξ
  have he : sheetReflectionEnergy metalReflection (grapheneReflection g v) ℏ D =
      -(ℏ / (4*π^2)) * ∫ q in Ioi 0, f q := by
    simp [sheetReflectionEnergy, f, physical, integral_neg, mul_neg]
  change sheetReflectionEnergy metalReflection (grapheneReflection g v) ℏ D = _
  rw [he]
  have hsub := integral_comp_mul_left_Ioi' f 0 (inv_pos.mpr hD)
  simp only [mul_zero, smul_eq_mul] at hsub
  rw [← hsub]
  have hred : (∫ u in Ioi 0, f (D⁻¹*u)) = ∫ u in Ioi 0, (L/D^2) * radial g v L u := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    change (D⁻¹*u) * (∫ ξ in Ioi 0, physical g v D (D⁻¹*u) ξ) = _
    rw [show D⁻¹*u = u/D by ring, inner_substitution hg hv hL hu]
    dsimp [radial, D]
    ring
  rw [hred, integral_const_mul]
  change _ = -(ℏ / (4*π^2)) * (L / D^3) * _
  ring

/-- The coefficient of the logarithmic enhancement in the mixed Stern–Dirac energy.
The reference separation changes only subleading terms. -/
theorem tendsto_mixedSheetEnergy {g v ℏ D₀ : ℝ} (hg : 0 < g) (hv : 0 < v) (_hh : 0 < ℏ)
    (h₀ : 0 < D₀) :
    Tendsto (fun D => -D^3 * sheetReflectionEnergy metalReflection (grapheneReflection g v) ℏ D /
      log (D / D₀)) atTop (𝓝 (ℏ*g / (32*π^2))) := by
  have hL := tendsto_log_atTop.atTop_div_const (by norm_num : (0:ℝ)<2)
  have hA := (radial_limit hg hv).comp hL
  have hc : Tendsto (fun D : ℝ => 1 - log D₀ * (log D)⁻¹) atTop (𝓝 1) := by
    simpa [Pi.sub_def] using (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_inv_atTop_zero.comp tendsto_log_atTop).const_mul (log D₀))
  have h := (hA.const_mul (ℏ / (8*π^2))).div hc one_ne_zero
  have he : ℏ / (8*π^2) * (g/4) / 1 = ℏ*g / (32*π^2) := by ring
  rw [← he]
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ), eventually_gt_atTop D₀] with D hD hD'
  have hp : 0 < D := by linarith
  have hl := log_pos hD
  have hn : log D - log D₀ ≠ 0 := sub_ne_zero.mpr (log_lt_log h₀ hD').ne'
  have hsub := energy_substitution hg hv (half_pos hl) ℏ
  simp only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), exp_log hp] at hsub
  change (ℏ / (8*π^2) * (∫ u in Ioi 0, radial g v (log D / 2) u)) /
    (1 - log D₀ * (log D)⁻¹) = _
  rw [hsub, log_div hp.ne' h₀.ne']
  have hden : 1 - log D₀ * (log D)⁻¹ = (log D - log D₀) / log D := by field_simp
  rw [hden]
  field_simp
  ring

end QM.Dispersion
