/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Bands.Response.Wave

/-!
# Compressibility when many levels fit inside the thermal window

A secant between positive levels is squeezed between its
endpoint slopes. The only possible total discrepancy comes
from a bounded number of terms near the Fermi points.

## Main results

* `uniform_wave` bounds the difference by a multiple of β over size.
* `warm_limit` gives the metallic density of states at zero energy.
-/

namespace QM.Finite.Bands.Response

noncomputable section
open Matrix Real QM.Finite
open scoped Matrix.Norms.L2Operator

variable {β x y : ℝ}

namespace Metal

variable {n j : ℕ}
open Filter Topology

lemma pair_sums (hb : 0 < β) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), diag n β j) - diag n β 0 ≤
      ∑ j ∈ Finset.range n, pair n β j ∧
    (∑ j ∈ Finset.range n, pair n β j) ≤
      (∑ j ∈ Finset.range (n+1), diag n β j) - diag n β n := by
  constructor
  · rw [Finset.sum_range_succ',add_sub_cancel_right]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    exact (secant hb (level_pos hj'.le).le (rising hj').le).1
  · rw [Finset.sum_range_succ,add_sub_cancel_right]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    exact (secant hb (level_pos hj'.le).le (rising hj').le).2

theorem uniform_wave (hb : 0 < β) (n : ℕ) :
    |uniform n β - wave n β| ≤ β/size n := by
  obtain ⟨hl,hu⟩ := pair_sums hb n
  have hc : diag n β 0 ≤ central n β ∧ central n β ≤ β/4 :=
    crossing hb (level_pos (Nat.zero_le n))
  have hd : diag n β 0 ≤ β/4 := peak hb _
  have hn : 0 < diag n β n := positive hb _
  have hs := size_pos n
  rw [uniform,wave,abs_le]
  constructor <;> field_simp <;> linarith

theorem warm_limit {α : Type*} {l : Filter α} {N : α → ℕ} {B : α → ℝ}
    (hn : Tendsto N l atTop) (hb : Tendsto B l atTop)
    (ht : Tendsto (fun k => B k / size (N k)) l (𝓝 0)) :
    Tendsto (fun k => uniform (N k) (B k)) l (𝓝 (1/(2*π))) := by
  have hu : Tendsto (fun k => uniform (N k) (B k)-wave (N k) (B k)) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [hb.eventually (eventually_gt_atTop 0)] with k hk
    rw [Real.norm_eq_abs]
    exact uniform_wave hk _
  simpa only [sub_add_cancel,zero_add] using hu.add (wave_limit hn hb)

end Metal

end

end QM.Finite.Bands.Response
