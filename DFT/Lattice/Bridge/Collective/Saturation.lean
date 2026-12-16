/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Collective.Selected

/-!
# Saturation does not determine the susceptibility

Under the same diverging total bias, all these sources
select saturated order. The derivative retains a separate
scale given by the volume times the squared source.

## Main results

* `selection` gives the simultaneous order and response limits.
-/

namespace DFT.Lattice.Bridge.Collective

noncomputable section
open Real Filter Topology

variable {L : ℕ} {β h : ℝ}

theorem selection (hb : 0 < β) {H : ℕ → ℝ}
    (hp : ∀ᶠ L in atTop, 0 < H L) (hz : Tendsto H atTop (𝓝 0))
    (ht : Tendsto (fun L : ℕ => L*H L) atTop atTop) :
    Tendsto (fun L => order L β (H L)) atTop (𝓝 (1/2)) ∧
    Tendsto (fun L : ℕ => 2*β*L*(H L)^2*deriv (order L β) (H L)) atTop (𝓝 1) := by
  have hw := ht.const_mul_atTop (by positivity : 0 < 2*β)
  constructor
  · have hh := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hw
    have hu : Tendsto (fun L => 1/2 - order L β (H L)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
      · filter_upwards [hp,eventually_gt_atTop 0] with L hh hl
        exact (bound hl hb hh).1
      · filter_upwards [hp,eventually_gt_atTop 0] with L hh hl
        refine (bound hl hb hh).2.trans (one_div_le_one_div_of_le (by positivity) ?_)
        have hs := mul_le_mul_of_nonneg_left (add_one_le_exp (2*β*H L))
          (Nat.cast_nonneg L : (0 : ℝ) ≤ L)
        linarith
    simpa only [sub_sub_cancel,sub_zero] using hu.const_sub (1/2 : ℝ)
  · have hx : Tendsto (fun L => 2*β*H L) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa only [mul_zero] using hz.const_mul (2*β)
      · exact hp.mono fun L hl => mul_pos (by positivity : 0 < 2*β) hl
    have hy : Tendsto (fun L => 2*β*H L*(L+1 : ℝ)) atTop atTop := by
      refine tendsto_atTop_mono' _ ?_ hw
      filter_upwards [hp] with L hl
      linarith [show 0 < 2*β*H L by positivity]
    have hs := (small_argument.comp hx).sub (large_argument.comp hy)
    rw [sub_zero] at hs
    refine hs.congr' ?_
    filter_upwards [hp,eventually_gt_atTop 0] with L hh hl
    exact (scaled_slope hl hb hh).symm

end

end DFT.Lattice.Bridge.Collective
