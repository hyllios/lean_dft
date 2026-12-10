/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Analysis.SpecialFunctions.MacdonaldZero
import QM.Dispersion.MetallicSheet

/-!
# Dispersion energy of two identical metallic wires

The isolated and coupled plasmon frequencies use the order-zero Macdonald
kernel at the transverse cutoff and at the separation of the two wires.

## Main results

* `integrableOn_wireModeShift` gives absolute convergence for every separation above the cutoff.
* `tendsto_metallicWireEnergy` computes the leading energy per unit length.
-/

open Filter MeasureTheory Real Set Topology

namespace QM.Dispersion

/-- Coupled zero-point mode sum minus the two isolated modes, at positive momentum. -/
noncomputable def wireModeShift (A b D q : ℝ) :=
  let a := macdonaldZero (b*q)
  let c := macdonaldZero (D*q)
  A*q*(√(a+c) + √(a-c) - 2*√a)

/-- Nonretarded zero-point interaction energy per unit length. -/
noncomputable def metallicWireEnergy (ℏ A b D : ℝ) :=
  ℏ / (2*π) * ∫ q in Ioi (0:ℝ), wireModeShift A b D q

-- Rationalizing the two square roots extends the deficit divided by r² to r=0.
private noncomputable def shape (r : ℝ) :=
  2 / ((1 + √(1+r)*√(1-r)) * (2 + (√(1+r) + √(1-r))))

private lemma shape_bounds (r : ℝ) : 0 < shape r ∧ shape r ≤ 1 := by
  let a := √(1+r)
  let b := √(1-r)
  have ha : 0 ≤ a := sqrt_nonneg _
  have hb : 0 ≤ b := sqrt_nonneg _
  change 0 < 2 / ((1+a*b)*(2+(a+b))) ∧ _ ≤ 1
  refine ⟨by positivity, (div_le_one (by positivity)).2 ?_⟩
  nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) (add_nonneg ha hb)]

private lemma shape_eq {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    plasmonDeficit r = r^2 * shape r := by
  let a := √(1+r)
  let b := √(1-r)
  have ha : a^2 = 1+r := sq_sqrt (by linarith)
  have hb : b^2 = 1-r := sq_sqrt (by linarith)
  have hab : (a*b)^2 = 1-r^2 := by rw [mul_pow, ha, hb]; ring
  have he : (2-a-b)*(2+(a+b)) = 2*(1-a*b) := by nlinarith
  have hp : (1+a*b)*(2+(a+b)) ≠ 0 := by dsimp [a,b]; positivity
  change 2-a-b = r^2 * (2 / ((1+a*b)*(2+(a+b))))
  rw [← mul_div_assoc, eq_div_iff hp]
  calc _ = ((2-a-b)*(2+(a+b))) * (1+a*b) := by ring
       _ = _ := by rw [he]; nlinarith

private noncomputable def radial (L u : ℝ) :=
  let a := macdonaldZero (u * exp (-L))
  u * macdonaldZero u ^ 2 * (L/a) ^ (3/2 : ℝ) * shape (macdonaldZero u / a)

private lemma radial_bound {L u : ℝ} (hL : 0 < L) (hu : 0 < u) :
    ‖radial L u‖ ≤ π/2 * exp (-(1/2)*u) := by
  let a := macdonaldZero (u * exp (-L))
  have ha : 0 < a := macdonaldZero_pos (mul_pos hu (exp_pos _))
  have hl : L/a ≤ exp u := by
    apply (div_le_iff₀ ha).2
    have hh := mul_le_mul_of_nonneg_right (macdonaldZero_log_lower hu hL) (exp_pos u).le
    rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] at hh
    simpa [mul_comm, a] using hh
  have hpow := rpow_le_rpow (div_nonneg hL.le ha.le) hl (by norm_num : (0:ℝ) ≤ 3/2)
  rw [← exp_mul] at hpow
  have hn := shape_bounds (macdonaldZero u / a)
  change ‖u * macdonaldZero u ^ 2 * (L/a) ^ (3/2:ℝ) * shape _‖ ≤ _
  rw [norm_of_nonneg (mul_nonneg (by positivity) hn.1.le)]
  calc _ ≤ u * macdonaldZero u ^ 2 * (L/a) ^ (3/2:ℝ) :=
             mul_le_of_le_one_right (by positivity) hn.2
       _ ≤ (π/2 * exp (-2*u)) * exp (u*(3/2)) :=
             mul_le_mul (macdonaldZero_sq_bound hu) hpow (by positivity) (by positivity)
       _ = _ := by rw [mul_assoc, ← exp_add]; congr 2; ring

private lemma measurable_radial (L : ℝ) : Measurable (radial L) := by
  have ha : Measurable (fun u : ℝ => macdonaldZero (u * exp (-L))) :=
    measurable_macdonaldZero.comp (measurable_id.mul_const _)
  have hc : Measurable shape := by unfold shape; fun_prop
  exact ((measurable_id.mul (measurable_macdonaldZero.pow_const 2)).mul
    ((measurable_const.div ha).pow_const (3/2:ℝ))).mul
    (hc.comp (measurable_macdonaldZero.div ha))

private lemma radial_int {L : ℝ} (hL : 0 < L) : IntegrableOn (radial L) (Ioi 0) := by
  apply ((integrableOn_exp_mul_Ioi (by norm_num : -(1/2:ℝ)<0) 0).const_mul (π/2)).mono'
    (measurable_radial L).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu using
    radial_bound hL hu

private lemma radial_limit {u : ℝ} (hu : 0 < u) :
    Tendsto (fun L => radial L u) atTop (𝓝 (u * macdonaldZero u ^ 2 / 4)) := by
  let a (L : ℝ) := macdonaldZero (u * exp (-L))
  have hl : Tendsto (fun L => L / a L) atTop (𝓝 1) := by
    simpa [a] using (tendsto_macdonaldZero_log hu).inv₀ one_ne_zero
  have hr : Tendsto (fun L => macdonaldZero u / a L) atTop (𝓝 0) := by
    have h := (hl.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))).const_mul (macdonaldZero u)
    apply (show Tendsto (fun L => macdonaldZero u * ((L/a L)*L⁻¹)) atTop (𝓝 0) by
      simpa only [one_mul, mul_zero] using h).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    field_simp
  have hc : ContinuousAt shape 0 := by
    unfold shape
    fun_prop (disch := norm_num)
  have he : shape 0 = 1/4 := by norm_num [shape]
  have hs := hc.tendsto.comp hr
  rw [he] at hs
  have hp := hl.rpow_const (p := (3/2:ℝ)) (Or.inl one_ne_zero)
  simpa [radial, a, Function.comp_def, div_eq_mul_inv] using
    ((hp.const_mul (u * macdonaldZero u ^ 2)).mul hs)

private lemma integral_limit :
    Tendsto (fun L => ∫ u in Ioi 0, radial L u) atTop (𝓝 (1/8:ℝ)) := by
  have hh : Tendsto (fun L => ∫ u in Ioi 0, radial L u) atTop
      (𝓝 (∫ u in Ioi (0:ℝ), u*macdonaldZero u^2 / 4)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun u => π/2 * exp (-(1/2)*u))
    · exact Eventually.of_forall fun L => (measurable_radial L).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu using
        radial_bound hL hu
    · exact (integrableOn_exp_mul_Ioi (by norm_num : -(1/2:ℝ)<0) 0).const_mul _
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu using
        radial_limit hu
  rw [integral_div, integral_mul_macdonaldZero_sq] at hh
  convert hh using 2
  norm_num

private lemma split_modes {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hle : c ≤ a) :
    √(a+c) + √(a-c) - 2*√a = -(c^2 / a^(3/2:ℝ)) * shape (c/a) := by
  have hp : a * (1+c/a) = a+c := by field_simp
  have hm : a * (1-c/a) = a-c := by field_simp
  have hs : √a * a ^ (3/2:ℝ) = a^2 := by
    rw [sqrt_eq_rpow, ← rpow_add ha]
    norm_num
  have he := shape_eq (div_nonneg hc ha.le) ((div_le_one ha).2 hle)
  calc _ = -√a * plasmonDeficit (c/a) := by
             rw [← hp, ← hm, sqrt_mul ha.le, sqrt_mul ha.le]; unfold plasmonDeficit; ring
       _ = _ := by
             rw [he]
             field_simp [rpow_pos_of_pos ha (3/2:ℝ) |>.ne']
             linear_combination -(c^2 * shape (c/a)) * hs

private lemma mode_rescale {b D q : ℝ} (hb : 0 < b) (hD : b < D) (hq : 0 < q) (A : ℝ) :
    let L := log (D/b)
    wireModeShift A b D q = (-A / (D * L^(3/2:ℝ))) * radial L (D*q) := by
  have hd := hb.trans hD
  have hl := log_pos ((one_lt_div hb).2 hD)
  have he : D*q*exp (-log (D/b)) = b*q := by
    rw [exp_neg, exp_log (div_pos hd hb)]; field_simp
  have ha := macdonaldZero_pos (mul_pos hb hq)
  have hc := macdonaldZero_pos (mul_pos hd hq)
  have hm := macdonaldZero_antitone (mul_pos hb hq) (mul_le_mul_of_nonneg_right hD.le hq.le)
  dsimp only [wireModeShift, radial]
  rw [he, split_modes ha hc.le hm, div_rpow hl.le ha.le]
  field_simp [ne_of_gt (rpow_pos_of_pos hl (3/2:ℝ))]

/-- Absolute convergence of the difference of the coupled and isolated mode sums. -/
theorem integrableOn_wireModeShift {b D : ℝ} (hb : 0 < b) (hD : b < D) (A : ℝ) :
    IntegrableOn (wireModeShift A b D) (Ioi 0) := by
  let L := log (D/b)
  have hl : 0 < L := log_pos ((one_lt_div hb).2 hD)
  have hi := (integrableOn_Ioi_comp_mul_left_iff (radial L) 0 (hb.trans hD)).2
    (by simpa using radial_int hl)
  apply (hi.const_mul (-A / (D * L^(3/2:ℝ)))).congr
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with q hq using
    (mode_rescale hb hD hq A).symm

/-- Leading zero-point energy per length as the separation grows at fixed transverse cutoff. -/
theorem tendsto_metallicWireEnergy {A b ℏ : ℝ} (hb : 0 < b) (_hA : 0 < A) (_hh : 0 < ℏ) :
    Tendsto (fun D => -D^2 * (log (D/b))^(3/2:ℝ) * metallicWireEnergy ℏ A b D) atTop
      (𝓝 (ℏ*A / (16*π))) := by
  have hl := tendsto_log_atTop.comp (tendsto_id.atTop_div_const hb)
  have H := (integral_limit.comp hl).const_mul (ℏ*A/(2*π))
  rw [show ℏ*A/(2*π) * (1/8:ℝ) = ℏ*A/(16*π) by ring] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop b] with D hD
  let L := log (D/b)
  have hd := hb.trans hD
  have hp : 0 < L := log_pos ((one_lt_div hb).2 hD)
  have he : (∫ q in Ioi 0, wireModeShift A b D q) =
      ∫ q in Ioi 0, (-A/(D*L^(3/2:ℝ))) * radial L (D*q) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ hq => mode_rescale hb hD hq A
  change ℏ*A/(2*π) * (∫ u in Ioi 0, radial L u) = -D^2 * L^(3/2:ℝ) * metallicWireEnergy ℏ A b D
  rw [metallicWireEnergy, he, integral_const_mul, integral_comp_mul_left_Ioi _ 0 hd, mul_zero,
    smul_eq_mul]
  field_simp [ne_of_gt (rpow_pos_of_pos hp (3/2:ℝ))]

end QM.Dispersion
