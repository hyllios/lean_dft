/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.ThomasFermi.Charge

/-!
# Continuity and decay of the Thomas–Fermi Coulomb field

Truncate the Coulomb kernel near the diagonal. The local majorant
from the nuclear attraction estimate controls the error uniformly.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology
open QM.ManyBody.LiebOxford (X)

namespace DFT.Continuum.ThomasFermi
noncomputable section

variable {c N : ℝ} {V ρ σ : X → ℝ}
variable {r : ℝ}

/-- Cap the Coulomb singularity inside radius `r`. -/
def cap (r : ℝ) (x : X) := (max r ‖x‖)⁻¹

/-- Potential produced with the capped kernel. -/
def smooth (r : ℝ) (ρ : X → ℝ) (y : X) := ∫ x, cap r (x - y) * ρ x

theorem cap_cont (hr : 0 < r) : Continuous (cap r) :=
  (continuous_const.max continuous_norm).inv₀ fun _ => (hr.trans_le (le_max_left _ _)).ne'

theorem cap_nn (hr : 0 < r) (x : X) : 0 ≤ cap r x :=
  inv_nonneg.mpr (hr.le.trans (le_max_left _ _))

private theorem cap_bound (hr : 0 < r) (h : Trial ρ) (x y : X) :
    ‖cap r (x - y) * ρ x‖ ≤ r⁻¹ * ρ x := by
  rw [Real.norm_of_nonneg (mul_nonneg (cap_nn hr _) (h.nn _))]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hr (le_max_left _ _)) (h.nn x)

private theorem smooth_cont (hr : 0 < r) (h : Trial ρ) : Continuous (smooth r ρ) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  have hm := h.meas
  have hc := cap_cont hr
  exact tendsto_integral_filter_of_dominated_convergence (fun x => r⁻¹ * ρ x)
    (.of_forall fun _ => by fun_prop)
    (.of_forall fun z => .of_forall fun x => cap_bound hr h x z)
    (h.mass.const_mul _) (.of_forall fun x =>
      ((hc.tendsto _).comp (tendsto_id.const_sub x)).mul_const _)

theorem far (x : X) : Tendsto (fun y : X => ‖x - y‖) (cocompact X) atTop := by
  apply tendsto_atTop_mono (f := fun y => ‖y‖ - ‖x‖)
  · intro y
    rw [norm_sub_rev]
    exact norm_sub_norm_le _ _
  exact tendsto_atTop_add_const_right _ (-‖x‖) tendsto_norm_cocompact_atTop

private theorem smooth_zero (hr : 0 < r) (h : Trial ρ) :
    Tendsto (smooth r ρ) (cocompact X) (𝓝 0) := by
  have hm := h.meas
  have hc := cap_cont hr
  have : IsCountablyGenerated (cocompact X) := by
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]; infer_instance
  rw [← integral_zero X ℝ (μ := volume)]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => r⁻¹ * ρ x)
    (.of_forall fun _ => by fun_prop)
    (.of_forall fun z => .of_forall fun x => cap_bound hr h x z)
    (h.mass.const_mul _) (.of_forall fun x => ?_)
  have hu := tendsto_atTop_mono (fun y => le_max_right r ‖x - y‖) (far x)
  simpa only [zero_mul, Pi.inv_apply, cap] using hu.inv_tendsto_atTop.mul_const (ρ x)

private theorem small_core (hc : 0 < c) :
    Tendsto (fun r : ℝ => ∫ x in ball (0 : X) r, core c c x) (𝓝[>] 0) (𝓝 0) := by
  apply (core_int hc c).tendsto_setIntegral_nhds_zero
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have he := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (ht.pow 3))
    (b := volume (ball (0 : X) 1)) (Or.inr measure_ball_lt_top.ne)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    ENNReal.ofReal_zero, zero_mul] at he
  refine he.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with r hr
  simp only [Function.comp_apply, volume.addHaar_ball_of_pos _ (show 0 < r from hr),
    finrank_euclideanSpace_fin]

private theorem uniform_error (hc : 0 < c) (hr : 0 < r) (h : Trial ρ) (y : X) :
    dist (field ρ y) (smooth r ρ y) ≤
      c * ((∫ x, power (ρ x)) + ∫ x, ρ x) + ∫ x in ball (0 : X) r, core c c x := by
  let w := (ball (0 : X) r).indicator (core c c)
  have hw : Integrable w := (core_int hc c).indicator measurableSet_ball
  have hi := (measurePreserving_sub_right volume y).integrable_comp_of_integrable hw
  have hm := h.meas
  have hh := cap_cont hr
  have hj : Integrable fun x => cap r (x - y) * ρ x :=
    (h.mass.const_mul r⁻¹).mono' (by fun_prop) (.of_forall fun x => cap_bound hr h x y)
  have hp := (unit_charge y).attraction h
  have hl : smooth r ρ y ≤ field ρ y := by
    refine integral_mono_ae hj hp ?_
    filter_upwards [Measure.ae_ne volume y] with x hx
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (norm_sub_pos_iff.mpr hx) (le_max_right _ _)) (h.nn x)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hl), field, smooth, ← integral_sub hp hj]
  have he := integral_mono (hp.sub hj)
    (((h.kin.const_mul c).add (h.mass.const_mul c)).add hi) fun x => by
      simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply]
      by_cases hx : x - y ∈ ball (0 : X) r
      · rw [show w (x - y) = _ from indicator_of_mem hx (core c c)]
        exact (sub_le_self _ (mul_nonneg (cap_nn hr _) (h.nn x))).trans
          (core_bound hc hc _ (h.nn x))
      · have hu : r ≤ ‖x - y‖ := by simpa [mem_ball] using hx
        rw [show w (x - y) = 0 from indicator_of_notMem hx _, cap, max_eq_right hu, point,
          sub_self, add_zero]
        exact add_nonneg (mul_nonneg hc.le (power_nonneg (h.nn x))) (mul_nonneg hc.le (h.nn x))
  rw [integral_add' ((h.kin.const_mul c).add (h.mass.const_mul c)) hi,
    integral_add' (h.kin.const_mul c) (h.mass.const_mul c), integral_const_mul, integral_const_mul,
    Function.comp_def, integral_sub_right_eq_self w] at he
  rw [mul_add, ← integral_indicator measurableSet_ball]
  exact he

theorem Trial.uniform (h : Trial ρ) :
    TendstoUniformly (fun r => smooth r ρ) (field ρ) (𝓝[>] 0) := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  let M := (∫ x, power (ρ x)) + ∫ x, ρ x
  have ht : Tendsto (fun c : ℝ => c) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  obtain ⟨c, hc, hsmall⟩ := (eventually_mem_nhdsWithin.and ((ht.mul_const M).eventually
    (gt_mem_nhds (show (0 : ℝ) * M < ε by simpa)))).exists
  have hc' : 0 < c := hc
  filter_upwards [eventually_mem_nhdsWithin, (small_core hc').eventually
    (gt_mem_nhds (sub_pos.mpr (show c * M < ε from hsmall)))] with r hr hcore
  intro y
  exact (uniform_error hc' hr h y).trans_lt (by linarith)

theorem Trial.field_cont (h : Trial ρ) : Continuous (field ρ) :=
  h.uniform.continuous (Eventually.frequently
    (eventually_mem_nhdsWithin.mono fun _ hr => smooth_cont hr h))

theorem Trial.field_zero (h : Trial ρ) : Tendsto (field ρ) (cocompact X) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨r, hr, he⟩ := (eventually_mem_nhdsWithin.and
    (Metric.tendstoUniformly_iff.mp h.uniform (ε / 2) (by positivity))).exists
  filter_upwards [Metric.tendsto_nhds.mp (smooth_zero hr h) (ε / 2) (by positivity)] with y hy
  exact (dist_triangle _ (smooth r ρ y) _).trans_lt (by linarith [he y])

end
end DFT.Continuum.ThomasFermi
