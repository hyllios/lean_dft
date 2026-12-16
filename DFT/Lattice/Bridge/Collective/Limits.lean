/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Collective.Weights

/-!
# Noncommuting source, volume and cooling limits

A shift of one level in the finite geometric distribution gives
an exact mean and a uniform bound without differentiating a
singular closed formula at zero source.

## Main results

* `bound` controls the error from saturation.
* `remove`, `volume` and `cool` give the three limits.
-/

namespace DFT.Lattice.Bridge.Collective

noncomputable section
open Matrix QM.ManyBody Finset HardCore

variable {L : ℕ}
open Real Filter Topology

lemma shift (L : ℕ) (β h : ℝ) :
    (exp (2*β*h) - 1) * moment L β h =
      Z L β h - (L+1 : ℝ)*weight β h L := by
  have he (k : ℕ) : exp (2*β*h) * weight β h (k+1) = weight β h k := by
    rw [weight,weight,← exp_add]
    push_cast
    ring_nf
  have hm : exp (2*β*h) * moment L β h =
      ∑ k ∈ range L, (k+1 : ℝ)*weight β h k := by
    rw [moment,sum_range_succ']
    simp only [Nat.cast_zero,zero_mul,add_zero,mul_sum]
    apply sum_congr rfl
    intro k _
    rw [mul_left_comm,he,Nat.cast_succ]
  rw [sub_mul,hm,one_mul,moment,Z,sum_range_succ _ L,sum_range_succ _ L]
  simp_rw [add_mul,one_mul,sum_add_distrib]
  ring

variable {β h : ℝ}

theorem bound (hL : 0 < L) (hb : 0 < β) (hh : 0 < h) :
    0 ≤ 1 / 2 - order L β h ∧
    1 / 2 - order L β h ≤ 1 / ((L : ℝ)*(exp (2*β*h) - 1)) := by
  have ht := Z_pos L β h
  have hp : 0 < exp (2*β*h)-1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  rw [order,sub_sub_cancel]
  constructor
  · have hm : 0 ≤ moment L β h :=
      sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (exp_pos _).le
    positivity
  have hn : 0 ≤ (L+1 : ℝ)*weight β h L := by unfold weight; positivity
  field_simp
  nlinarith [shift L β h]

theorem remove (hL : 0 < L) (β : ℝ) :
    Tendsto (order L β) (𝓝[>] 0) (𝓝 0) := by
  simpa only [unbiased hL] using (slope hL β).continuousAt.continuousWithinAt
    (s := Set.Ioi 0) |>.tendsto

theorem volume (hb : 0 < β) (hh : 0 < h) :
    Tendsto (fun L => order L β h) atTop (𝓝 (1/2)) := by
  have hp : 0 < exp (2*β*h)-1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  have hz : Tendsto (fun L : ℕ => 1 / ((L : ℝ)*(exp (2*β*h) - 1))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hp)
  have he : Tendsto (fun L => 1/2 - order L β h) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
      ((eventually_gt_atTop 0).mono fun _ hl => (bound hl hb hh).1)
      ((eventually_gt_atTop 0).mono fun _ hl => (bound hl hb hh).2)
  simpa only [sub_sub_cancel,sub_zero] using he.const_sub (1/2 : ℝ)

theorem cool (hL : 0 < L) (hh : 0 < h) :
    Tendsto (fun β => order L β h) atTop (𝓝 (1/2)) := by
  have hp : Tendsto (fun β : ℝ => exp (2*β*h)-1) atTop atTop := by
    simp only [sub_eq_add_neg]
    exact tendsto_atTop_add_const_right _ _ (tendsto_exp_atTop.comp
      ((tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_mul_const hh))
  have hz : Tendsto (fun β : ℝ => 1 / ((L : ℝ)*(exp (2*β*h) - 1))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hp.const_mul_atTop (by positivity))
  have he : Tendsto (fun β => 1/2 - order L β h) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
      ((eventually_gt_atTop 0).mono fun _ hb => (bound hL hb hh).1)
      ((eventually_gt_atTop 0).mono fun _ hb => (bound hL hb hh).2)
  simpa only [sub_sub_cancel,sub_zero] using he.const_sub (1/2 : ℝ)

end

end DFT.Lattice.Bridge.Collective
