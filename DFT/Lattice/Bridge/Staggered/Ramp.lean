/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Staggered.Sectors

/-!
# A primitive for the level occupation

The logarithmic partition function of one level, divided by
inverse temperature, converges to the positive part.

## Main results

* `ramp_deriv` identifies the complementary Fermi factor.
* `ramp_limit` gives the limiting corner.
-/

namespace DFT.Lattice.Bridge.Staggered

noncomputable section
open Matrix QM.ManyBody PairedSites Onsite
open scoped ComplexOrder
open Real QM.Green Filter Topology

def ramp (β x : ℝ) := log (exp (β*x) + 1) / β

lemma ramp_deriv {β : ℝ} (hb : 0 < β) (x : ℝ) :
    HasDerivAt (ramp β) (1 - fermi β 0 x) x := by
  have he := (((((hasDerivAt_id' x).const_mul β).exp).add_const 1).log
    (by positivity)).div_const β
  convert he using 1
  · rfl
  rw [fermi,sub_zero]
  field_simp
  ring

lemma ramp_neg {β : ℝ} (hb : 0 < β) (x : ℝ) :
    ramp β x = x + ramp β (-x) := by
  have hp := exp_pos (β*x)
  rw [ramp,ramp,mul_neg,exp_neg,show exp (β*x) + 1 = exp (β*x) * ((exp (β*x))⁻¹ + 1) by
    rw [mul_add,mul_inv_cancel₀ hp.ne',mul_one,add_comm],log_mul hp.ne' (by positivity),log_exp]
  field_simp

private lemma low {x : ℝ} (hx : x ≤ 0) : Tendsto (fun β => ramp β x) atTop (𝓝 0) := by
  rcases hx.eq_or_lt with rfl | hx
  · simpa only [ramp,mul_zero,exp_zero,id_eq] using
      (tendsto_const_nhds (x := log (1+1))).div_atTop (tendsto_id (α := ℝ))
  have he : Tendsto (fun β : ℝ => exp (β*x)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg hx)
  exact ((he.add_const 1).log (by norm_num)).div_atTop tendsto_id

theorem ramp_limit (x : ℝ) : Tendsto (fun β => ramp β x) atTop (𝓝 (max x 0)) := by
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx]
    exact low hx
  rw [max_eq_left hx]
  have h := (low (neg_nonpos.mpr hx)).const_add x
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hb
  exact (ramp_neg hb x).symm

end

end DFT.Lattice.Bridge.Staggered
