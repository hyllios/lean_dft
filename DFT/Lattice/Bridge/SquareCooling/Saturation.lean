/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.SquareCooling.Scaled

/-!
# Saturation at large visible bias

At any fixed positive inverse temperature the visible imbalance
goes to one as its field grows. This gives existence of a
symmetric thermal inverse at the desired density.

## Main results

* `large_field` computes the limiting density coordinate.
* `exists_bias` finds a solution strictly above three quarters.
-/

namespace DFT.Lattice.Bridge.SquareCooling

noncomputable section
open Real Matrix Filter Topology
open DFT.Lattice.HK DFT.Lattice.KohnSham.Thermal Square
open Ensemble.SquareGOK (radius radius_pos radius_sq)

variable {u a β : ℝ}

lemma radius_ge (u : ℝ) : u ≤ radius u := Real.le_sqrt_of_sq_le (by nlinarith)

lemma radius_top : Tendsto radius atTop atTop := tendsto_atTop_mono radius_ge tendsto_id

lemma ratio_top : Tendsto ratio atTop (𝓝 1) := by
  have he := (tendsto_const_nhds (x := (1 : ℝ))).sub radius_top.inv_tendsto_atTop
  rw [sub_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' he tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have hh := radius_pos x
    change 1 - (radius x)⁻¹ ≤ x / radius x
    field_simp
    nlinarith [radius_sq x]
  exact Eventually.of_forall fun x => (div_le_one (radius_pos x)).mpr (radius_ge x)

lemma decay_top (hb : 0 < β) {f : ℝ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun u => decay β (f u)) atTop (𝓝 0) := by
  have he := hf.const_mul_atTop (by positivity : 0 < 2 * β)
  refine (tendsto_exp_neg_atTop_nhds_zero.comp he).congr fun x => ?_
  simp [decay]

lemma contrast_cont (β a : ℝ) : Continuous (fun u => contrast β u a) := by
  have hr : Continuous radius := by unfold radius; fun_prop
  have hs : Continuous (scale β) := continuous_const.mul hr
  have hp : Continuous (fun u => partition β u a) := by unfold partition; fun_prop
  exact (continuous_id.div hr (fun u => (radius_pos u).ne')).mul
    (((Real.continuous_exp.comp hs).sub (Real.continuous_exp.comp hs.neg)).div hp
      (fun u => (partition_pos β u a).ne'))

theorem large_field (hb : 0 < β) (a : ℝ) :
    Tendsto (fun u => contrast β u a) atTop (𝓝 1) := by
  have h₀ := decay_top hb radius_top
  have h₁ := decay_top hb (radius_top.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have h₂ : Tendsto (fun u => decay β (radius u - radius a)) atTop (𝓝 0) := by
    apply decay_top hb
    exact tendsto_atTop.2 fun k => (radius_top.eventually (eventually_ge_atTop (k + radius a))).mono
      fun u hu => by linarith
  have h₃ : Tendsto (fun u => decay β (radius u + radius a)) atTop (𝓝 0) := by
    apply decay_top hb
    exact tendsto_atTop_mono (fun u => le_add_of_nonneg_right (radius_pos a).le) radius_top
  have hd : Tendsto (fun u => den β u a) atTop (𝓝 1) := by
    have hh := (((h₁.const_add 1).add (h₀.const_mul 2)).add h₂).add h₃
    simpa [den] using hh
  have ht := ratio_top.mul ((h₁.const_sub 1).div hd one_ne_zero)
  rw [sub_zero,div_one,mul_one] at ht
  exact ht.congr fun u => (scaled _ _ _).symm

theorem exists_bias (hb : 0 < β) :
    ∃ u, 3 / 4 < u ∧ contrast β u 0 = 3 / 5 := by
  obtain ⟨v,hv,hv'⟩ := ((eventually_ge_atTop (3 / 4 : ℝ)).and
    ((large_field hb 0).eventually (lt_mem_nhds (by norm_num : (3 / 5 : ℝ) < 1)))).exists
  have hh := (below β 0 (by norm_num : (0 : ℝ) < 3 / 4)).trans_eq at_center
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc hv (contrast_cont β 0).continuousOn
    (show (3 / 5 : ℝ) ∈ Set.Icc _ _ from ⟨hh.le,hv'.le⟩)
  exact ⟨u,hu.1.lt_of_ne (by rintro rfl; exact hh.ne he),he⟩

end

end DFT.Lattice.Bridge.SquareCooling
