/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Staggered.Sectors

/-!
# Static staggered susceptibility

Differentiate the exact density map first. Only the subsequent
closure by a scalar coupling is a mean-field assumption.

## Main results

* `linearized` gives the unit-eigenvalue condition.
* `cold_slope` shows that the slope vanishes on cooling.
-/

namespace DFT.Lattice.Bridge.Staggered

noncomputable section
open Matrix QM.ManyBody PairedSites Onsite
open scoped ComplexOrder
open Real QM.Green Filter Topology

def susceptibility (β : ℝ) := β * exp β / (1 + exp β)^2
def feedback (β g l : ℝ) := g * response β l

lemma response_zero (β : ℝ) : response β 0 = 0 := by
  rw [response,zero_add,zero_sub,flip_fermi]
  ring

lemma response_continuous (β : ℝ) : Continuous (response β) := by
  unfold response fermi
  fun_prop (disch := intro; positivity)

private lemma derivative (β c : ℝ) :
    HasDerivAt (fun l => fermi β 0 (l+c)) (-(β*exp (β*c))/(exp (β*c)+1)^2) 0 := by
  have hd := (((((hasDerivAt_id' (0 : ℝ)).add_const c).const_mul β).exp).add_const 1).inv
    (by positivity)
  simp only [zero_add,mul_one] at hd
  simpa only [fermi,sub_zero,mul_comm,neg_div,Pi.inv_def] using hd

theorem response_deriv (β : ℝ) : HasDerivAt (response β) (susceptibility β) 0 := by
  have hp := derivative β 1
  have hm := derivative β (-1)
  have he := (((hp.const_sub 1).sub hm).div_const 2)
  simp only [mul_one,mul_neg,exp_neg,← sub_eq_add_neg] at he
  convert he using 1
  · rfl
  unfold susceptibility
  field_simp
  ring

theorem linearized (β g : ℝ) :
    HasDerivAt (feedback β g) (g * susceptibility β) 0 ∧
    ((∃ z : ℝ, z ≠ 0 ∧ deriv (feedback β g) 0 * z = z) ↔ g * susceptibility β = 1) := by
  have hd : HasDerivAt (feedback β g) (g * susceptibility β) 0 :=
    (response_deriv β).const_mul g
  refine ⟨hd,?_⟩
  rw [hd.deriv]
  constructor
  · rintro ⟨z,hz,h⟩
    exact mul_right_cancel₀ hz (h.trans (one_mul z).symm)
  intro h
  exact ⟨1,one_ne_zero,by rw [h,one_mul]⟩

theorem cold_slope : Tendsto susceptibility atTop (𝓝 0) := by
  have ht := tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  simp only [pow_one] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hb
    unfold susceptibility
    positivity
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hb
  rw [susceptibility,exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (exp_pos _)]
  nlinarith [mul_pos hb (exp_pos β)]

end

end DFT.Lattice.Bridge.Staggered
