/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.ThomasFermi.Stationary

/-!
# Large balls as tests for the screened charge

Of all balls with given radius, the centered ball gives the largest
Coulomb integral. A smaller concentric ball supplies the converse estimate.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology
open QM.ManyBody.LiebOxford (X)

namespace DFT.Continuum.ThomasFermi
noncomputable section

/-- Unit density on the open ball. -/
def cloud (R : ℝ) : X → ℝ := (ball 0 R).indicator fun _ => 1

/-- Volume of the unit ball. -/
def B := ∫ x, cloud 1 x

/-- Coulomb integral on the unit ball. -/
def J := ∫ x, point x * cloud 1 x

variable {R : ℝ}

theorem cloud_trial (R : ℝ) : Trial (cloud R) :=
  trial_indicator measurableSet_ball measure_ball_lt_top

theorem point_cloud (R : ℝ) : Integrable fun x => point x * cloud R x := by
  simpa only [sub_zero] using (unit_charge 0).attraction (cloud_trial R)

theorem J_pos : 0 < J := by
  have hb : 0 < B := by
    rw [B, cloud, integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one]
    exact ENNReal.toReal_pos (measure_ball_pos _ _ (by norm_num)).ne' measure_ball_lt_top.ne
  refine hb.trans_le (integral_mono_ae (cloud_trial 1).mass (point_cloud 1) ?_)
  filter_upwards [Measure.ae_ne volume (0 : X)] with x hx
  by_cases hu : ‖x‖ < 1
  · have hp := norm_pos_iff.mpr hx
    simpa [cloud, mem_ball, hu, point] using (one_le_inv₀ hp).mpr hu.le
  · simp [cloud, mem_ball, hu]

private theorem scale_cloud (hR : 0 < R) (x : X) : cloud 1 (R⁻¹ • x) = cloud R x := by
  have he : ‖R⁻¹ • x‖ < 1 ↔ ‖x‖ < R := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ hR, mul_one]
  by_cases hx : ‖x‖ < R <;> simp [cloud, mem_ball, hx, he]

theorem volume_cloud (hR : 0 < R) : ∫ x, cloud R x = R ^ 3 * B := by
  simpa only [scale_cloud hR, finrank_euclideanSpace_fin, smul_eq_mul, B] using
    volume.integral_comp_inv_smul_of_nonneg (cloud 1) hR.le

theorem center (hR : 0 < R) : (∫ x, point x * cloud R x) = J * R ^ 2 := by
  have he (x : X) : point (R⁻¹ • x) = R * point x := by
    rw [point, norm_smul, Real.norm_of_nonneg (by positivity), mul_inv, inv_inv, point]
  have hh := volume.integral_comp_inv_smul_of_nonneg
    (fun x => point x * cloud 1 x) hR.le
  simp only [scale_cloud hR, he, mul_assoc, integral_const_mul, finrank_euclideanSpace_fin,
    smul_eq_mul] at hh
  unfold J
  apply mul_left_cancel₀ hR.ne'
  rw [hh]
  ring

private theorem rearrange (hR : 0 < R) {x : X} (hx : x ≠ 0) {a : ℝ} (ha : 0 ≤ a)
    (ha' : a ≤ 1) :
    point x * a + R⁻¹ * cloud R x ≤ point x * cloud R x + R⁻¹ * a := by
  by_cases hu : ‖x‖ < R
  · have he : cloud R x = 1 := indicator_of_mem (by simpa using hu) _
    have hl := (one_div_le_one_div_of_le (norm_pos_iff.mpr hx) hu.le)
    simp only [one_div] at hl
    rw [he, point]
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr ha')]
  · have he : cloud R x = 0 := indicator_of_notMem (by simpa using hu) _
    have hl := one_div_le_one_div_of_le hR (le_of_not_gt hu)
    simp only [one_div] at hl
    rw [he, point]
    linarith only [mul_le_mul_of_nonneg_right hl ha]

theorem ball_upper (hR : 0 < R) (y : X) : field (cloud R) y ≤ J * R ^ 2 := by
  have hc := (cloud_trial R).mass
  have hm := measurePreserving_sub_right (volume : Measure X) y
  have hi := hm.integrable_comp_of_integrable (point_cloud R)
  have he := integral_mono_ae
    (((unit_charge y).attraction (cloud_trial R)).add
      ((hm.integrable_comp_of_integrable hc).const_mul R⁻¹))
    (hi.add (hc.const_mul R⁻¹)) <| by
      filter_upwards [Measure.ae_ne volume y] with x hx
      apply rearrange hR (sub_ne_zero.mpr hx) ((cloud_trial R).nn x)
      by_cases h : x ∈ ball (0 : X) R <;> simp [cloud, h]
  rw [integral_add' ((unit_charge y).attraction (cloud_trial R))
    ((hm.integrable_comp_of_integrable hc).const_mul R⁻¹),
    integral_add' hi (hc.const_mul R⁻¹), integral_const_mul, integral_const_mul,
    Function.comp_def, Function.comp_def, integral_sub_right_eq_self (cloud R),
    integral_sub_right_eq_self (fun x => point x * cloud R x),
    center hR] at he
  exact le_of_add_le_add_right he

theorem ball_lower (hR : 0 < R) (y : X) :
    J * (R ^ 2 - 2 * R * ‖y‖) ≤ field (cloud R) y := by
  by_cases hy : ‖y‖ < R
  · have hi := (measurePreserving_sub_right volume y).integrable_comp_of_integrable
      (point_cloud (R - ‖y‖))
    have he := integral_mono hi ((unit_charge y).attraction (cloud_trial R)) fun x => by
      change point (x - y) * cloud (R - ‖y‖) (x - y) ≤ point (x - y) * cloud R x
      apply mul_le_mul_of_nonneg_left _ ((unit_charge y).nn x)
      by_cases hx : x - y ∈ ball (0 : X) (R - ‖y‖)
      · have hx' : x ∈ ball (0 : X) R := by
          simp only [mem_ball, dist_zero_right] at hx ⊢
          linarith only [norm_le_norm_sub_add x y, hx]
        simp [cloud, hx, hx']
      · rw [cloud, indicator_of_notMem hx]
        exact (cloud_trial R).nn x
    rw [Function.comp_def, integral_sub_right_eq_self (fun x => point x * cloud (R - ‖y‖) x),
      center (sub_pos.mpr hy)] at he
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg ‖y‖])
      J_pos.le) he
  · refine (mul_nonpos_of_nonneg_of_nonpos J_pos.le ?_).trans ((cloud_trial R).field_nn y)
    nlinarith [mul_le_mul_of_nonneg_left (le_of_not_gt hy) hR.le]

end
end DFT.Continuum.ThomasFermi
