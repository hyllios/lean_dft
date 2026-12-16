/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.SpinBreaking.FieldLimits

/-!
# Taking the staggered field to zero on the exchange scale

The level splitting survives in scaled variables. The limiting
moment interpolates between the singlet and a polarized pair of
opposite spins. At fixed hopping the moment vanishes continuously
when the field is removed.

## Main results

* `field_scale` computes the moment on each ray h = c J.
* `order_of_limits` separates the two iterated limits.
-/

namespace DFT.Lattice.Bridge.SpinBreaking

noncomputable section
open Real Matrix HubbardDimer
open scoped ComplexConjugate
open Filter Topology

def scaleEnergy (c : ℝ) := (1+√(1+4*c^2))/2

lemma scale_positive (c : ℝ) : 0 < scaleEnergy c := by unfold scaleEnergy; positivity

lemma scale_value (c : ℝ) :
    2*(c/scaleEnergy c)/(1+(c/scaleEnergy c)^2) = 2*c/√(1+4*c^2) := by
  have he : scaleEnergy c * √(1+4*c^2) = scaleEnergy c ^ 2+c^2 := by
    unfold scaleEnergy
    linarith [Real.sq_sqrt (show 0 ≤ 1+4*c^2 by positivity)]
  have hp := scale_positive c
  rw [div_eq_div_iff (by positivity) (by positivity)]
  field_simp
  rw [mul_comm (4 : ℝ) (c^2)] at he
  linear_combination c*he

variable {U : ℝ} (hu : 0 < U)
include hu

lemma scaled_binding (c : ℝ) :
    Tendsto (fun t => binding t U (c*J t U)/J t U) (𝓝[>] 0) (𝓝 (scaleEnergy c)) := by
  have hj := gap_limit hu
  have hf := hj.const_mul c
  rw [mul_zero] at hf
  have hx := root_limit hu hf
  rw [abs_zero] at hx
  have hr := (hj.const_add U).div (hx.const_add U) (by positivity)
  rw [add_zero,div_self hu.ne'] at hr
  have hc : Continuous (fun r : ℝ => (r+√(r^2+4*c^2))/2) := by fun_prop
  have hl := (hc.tendsto 1).comp hr
  rw [one_pow] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact (scaled_root ht hu c).symm

theorem field_scale (c : ℝ) :
    Tendsto (fun t => staggered t U (c*J t U)) (𝓝[>] 0) (𝓝 (2*c/√(1+4*c^2))) := by
  have hb : Tendsto (fun t => tripletRatio t U (c*J t U)) (𝓝[>] 0)
      (𝓝 (c/scaleEnergy c)) := by
    apply ((tendsto_const_nhds (x := c)).div (scaled_binding hu c) (scale_positive c).ne').congr'
    filter_upwards with t
    rw [Pi.div_apply,tripletRatio,div_div_eq_mul_div]
  rw [← scale_value]
  exact moment_limit hu ((gap_limit hu).const_mul c) hb

theorem order_of_limits :
    Tendsto (fun h => limUnder (𝓝[>] (0 : ℝ)) (fun t => staggered t U h))
      (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun t => limUnder (𝓝[>] (0 : ℝ)) (staggered t U)) (𝓝[>] 0) (𝓝 0) := by
  constructor
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact (fixed_field hu hh).limUnder_eq.symm
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hh := ((response_deriv ht hu).continuousAt.continuousWithinAt
      (s := Set.Ioi 0)).tendsto
    rw [staggered_zero] at hh
    exact hh.limUnder_eq.symm

end

end DFT.Lattice.Bridge.SpinBreaking
