/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.SpinBreaking.Susceptibility
import DFT.Lattice.Bridge.SpinBreaking.Dissociation

/-!
# Vanishing hopping and the staggered response

The spin gap tends to zero and the susceptibility grows inversely
with the gap. A fixed positive field selects the fully staggered
state in the limit.

## Main results

* `scaled_susceptibility` evaluates J times the susceptibility.
* `fixed_field` gives the response to any fixed positive field.
-/

namespace DFT.Lattice.Bridge.SpinBreaking

noncomputable section
open Real Matrix HubbardDimer
open scoped ComplexConjugate
open Filter Topology

variable {U : ℝ} (hu : 0 < U)
include hu

lemma gap_limit : Tendsto (fun t => J t U) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun t => J t U) := by unfold J E0 cH; fun_prop
  have he := hc.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  simpa [J,E0,at_zero hu] using he

theorem scaled_susceptibility :
    Tendsto (fun t => J t U * susceptibility t U) (𝓝[>] 0) (𝓝 2) := by
  have hc : ContinuousAt (fun j => 2*(U+j)/(U+2*j)) 0 := by
    fun_prop (disch := norm_num; positivity)
  have he := hc.tendsto.comp (gap_limit hu)
  rw [show 2*(U+0)/(U+2*0) = 2 by field_simp; ring] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have := gap_positive ht U
  rw [Function.comp_apply,susceptibility]
  field_simp

variable {f : ℝ → ℝ} {a b : ℝ}

lemma root_limit (hf : Tendsto f (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun t => binding t U (f t)) (𝓝[>] 0) (𝓝 |a|) := by
  have he := (gap_limit hu).add hf.abs
  rw [zero_add] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hf.abs he ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact (field_sandwich ht hu (f t)).1
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact (field_sandwich ht hu (f t)).2.1

lemma moment_limit (hf : Tendsto f (𝓝[>] 0) (𝓝 a))
    (hb : Tendsto (fun t => tripletRatio t U (f t)) (𝓝[>] 0) (𝓝 b)) :
    Tendsto (fun t => staggered t U (f t)) (𝓝[>] 0) (𝓝 (2*b/(1+b^2))) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hi : Tendsto (fun t => ionicRatio t U (f t)) (𝓝[>] 0) (𝓝 0) := by
    have hh := (ht.const_mul 2).div ((root_limit hu hf).const_add U) (by positivity)
    rw [mul_zero,zero_div] at hh
    exact hh
  have hm := (((hi.pow 2).const_add 1).add (hb.pow 2))
  norm_num only [zero_pow,OfNat.ofNat_ne_zero,add_zero] at hm
  exact (hb.const_mul 2).div hm (by positivity)

theorem fixed_field {h : ℝ} (hh : 0 < h) :
    Tendsto (fun t => staggered t U h) (𝓝[>] 0) (𝓝 1) := by
  have hf : Tendsto (fun _ : ℝ => h) (𝓝[>] 0) (𝓝 h) := tendsto_const_nhds
  have hx := root_limit hu hf
  rw [abs_of_pos hh] at hx
  have hb : Tendsto (fun t => tripletRatio t U h) (𝓝[>] 0) (𝓝 1) := by
    have he := hf.div hx hh.ne'
    rw [div_self hh.ne'] at he
    exact he
  have he := moment_limit hu hf hb
  norm_num at he
  exact he

end

end DFT.Lattice.Bridge.SpinBreaking
