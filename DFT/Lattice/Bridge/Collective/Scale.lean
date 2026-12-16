/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Collective.Limits

/-!
# Resolving the inverse-volume scale

At a field of order the inverse volume, both endpoints of
the finite geometric sum contribute. The response has a
nontrivial limiting profile.

## Main results

* `closed` evaluates the finite-volume expectation.
* `scaling` gives the limit as the source vanishes.
-/

namespace DFT.Lattice.Bridge.Collective

noncomputable section
open Matrix QM.ManyBody Finset HardCore

variable {L : ℕ}
open Real Filter Topology

lemma partition_shift (L : ℕ) (β h : ℝ) :
    (exp (2*β*h)-1)*Z L β h =
      (exp (2*β*h*(L+1 : ℝ))-1)*weight β h L := by
  have he (k : ℕ) : exp (2*β*h) * weight β h (k+1) = weight β h k := by
    rw [weight,weight,← exp_add]
    push_cast
    ring_nf
  have hm : exp (2*β*h)*Z L β h = (∑ k ∈ range L, weight β h k) + exp (2*β*h) := by
    rw [Z,sum_range_succ',mul_add,mul_sum]
    simp only [he]
    simp [weight]
  have hw : exp (2*β*h*(L+1 : ℝ))*weight β h L = exp (2*β*h) := by
    rw [weight,← exp_add]
    ring_nf
  rw [sub_mul,hm,one_mul,Z,sum_range_succ,sub_mul,hw]
  ring

variable {β h c : ℝ}

theorem closed (hl : 0 < L) (hb : 0 < β) (hh : 0 < h) :
    order L β h = 1/2 - 1/(L*(exp (2*β*h)-1)) +
      (L+1 : ℝ)/(L*(exp (2*β*h*(L+1 : ℝ))-1)) := by
  have ha : 0 < exp (2*β*h)-1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  have hd : 0 < exp (2*β*h*(L+1 : ℝ))-1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  have hz := Z_pos L β h
  have he := shift L β h
  rw [show weight β h L = (exp (2*β*h)-1)*Z L β h/(exp (2*β*h*(L+1 : ℝ))-1) by
    rw [eq_div_iff hd.ne',partition_shift,mul_comm]] at he
  rw [order,show moment L β h = _ from (eq_div_iff ha.ne').mpr ((mul_comm _ _).trans he)]
  field_simp
  ring

def weak (β c : ℝ) (L : ℕ) := c / (β*(L+1 : ℝ))

private lemma scaled_exp (hc : 0 < c) :
    Tendsto (fun L : ℕ => (L+1 : ℝ)*(exp (2*c/(L+1 : ℝ))-1)) atTop (𝓝 (2*c)) := by
  have ht : Tendsto (fun L : ℕ => 2*c/(L+1 : ℝ)) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop),
      Eventually.of_forall fun L => ?_⟩
    change 2*c/(L+1 : ℝ) ≠ 0
    positivity
  have he := ((hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_exp 0)).comp ht).const_mul (2*c)
  rw [exp_zero,mul_one] at he
  apply he.congr
  intro L
  simp only [Function.comp_apply,smul_eq_mul,zero_add]
  field_simp

theorem scaling (hb : 0 < β) (hc : 0 < c) :
    Tendsto (weak β c) atTop (𝓝 0) ∧
    Tendsto (fun L => order L β (weak β c L)) atTop
      (𝓝 (1/2 - 1/(2*c) + 1/(exp (2*c)-1))) := by
  refine ⟨tendsto_const_nhds.div_atTop
    ((tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_mul_atTop hb),?_⟩
  have hq : Tendsto (fun L : ℕ => (L+1 : ℝ)/L) atTop (𝓝 1) := by
    have hh : Tendsto (fun L : ℕ => 1/(L : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hl := hh.const_add 1
    rw [add_zero] at hl
    apply hl.congr'
    filter_upwards [eventually_gt_atTop 0] with L hL
    field_simp
  have he := ((hq.div (scaled_exp hc) (by positivity)).const_sub (1/2)).add
    (hq.div_const (exp (2*c)-1))
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0] with L hL
  rw [closed hL hb (by unfold weak; positivity),weak,
    show 2*β*(c/(β*(L+1 : ℝ))) = 2*c/(L+1 : ℝ) by field_simp,
    div_mul_cancel₀ _ (by positivity : (L+1 : ℝ) ≠ 0)]
  have he' : 0 < exp (2*c/(L+1 : ℝ))-1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  have hf : 0 < exp (2*c)-1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  simp only [Pi.div_apply]
  field_simp

end

end DFT.Lattice.Bridge.Collective
