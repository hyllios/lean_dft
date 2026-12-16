/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.SquareCooling.Fit

/-!
# An exponentially small error in the visible density coordinate

Use the fitted density equation to express the difference
from the cold value as a positive sum of excitation weights.

## Main results

* `error_eq` identifies the lightest correction.
* `error_bound` controls the entire sum uniformly in the fitted field.
-/

namespace DFT.Lattice.Bridge.SquareCooling

noncomputable section
open Real Matrix Filter Topology
open DFT.Lattice.HK DFT.Lattice.KohnSham.Thermal Square
open Ensemble.SquareGOK (radius radius_pos radius_sq)

variable {u a β : ℝ}

def err (β : ℝ) := ratio (fit β) - 3 / 5

lemma error_eq (hb : 0 < β) :
    err β = (ratio (fit β) + 3 / 5) * decay β (2 * radius (fit β)) +
      3 / 5 * (2 * decay β (radius (fit β)) + decay β (radius (fit β) - 1) +
        decay β (radius (fit β) + 1)) := by
  have he := (fit_spec hb).2
  have hp := den_gt β (fit β) 0
  rw [scaled,← mul_div_assoc,div_eq_iff (by linarith),den,trivial_radius] at he
  unfold err
  linarith

lemma radius_lower (hb : 0 < β) : 5 / 4 < radius (fit β) := by
  have hh := (fit_spec hb).1
  have hp := radius_pos (fit β)
  nlinarith [radius_sq (fit β)]

lemma decay_anti (hb : 0 < β) {y z : ℝ} (h : y ≤ z) : decay β z ≤ decay β y := by
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (by linarith : -2 * β ≤ 0))

theorem error_bound (hb : 0 < β) :
    0 < err β ∧ err β ≤ 5 * decay β (1 / 4) := by
  have hp := radius_lower hb
  have hn := (div_le_one (radius_pos (fit β))).mpr (radius_ge (fit β))
  change ratio (fit β) ≤ 1 at hn
  refine ⟨sub_pos.mpr (at_center.symm.trans_lt (ratio_strict (fit_spec hb).1)),?_⟩
  have ha := decay_anti hb (show 1 / 4 ≤ 2 * radius (fit β) by linarith)
  have hc := decay_anti hb (show 1 / 4 ≤ radius (fit β) by linarith)
  have hd := decay_anti hb (show 1 / 4 ≤ radius (fit β) - 1 by linarith)
  have he := decay_anti hb (show 1 / 4 ≤ radius (fit β) + 1 by linarith)
  have hf := mul_le_mul_of_nonneg_right hn (decay_pos β (2 * radius (fit β))).le
  rw [error_eq hb]
  linarith [decay_pos β (1 / 4)]

lemma decay_quarter : Tendsto (fun β => decay β (1 / 4)) atTop (𝓝 0) := by
  have hh := (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).atTop_mul_const
    (by norm_num : (0 : ℝ) < 1 / 2)
  exact (tendsto_exp_neg_atTop_nhds_zero.comp hh).congr fun β => by
    change exp (-(β * (1/2))) = exp _
    congr 1
    ring

theorem error_zero : Tendsto err atTop (𝓝 0) := by
  have hh := decay_quarter.const_mul 5
  rw [mul_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with β hb using (error_bound hb).1.le
  filter_upwards [eventually_gt_atTop 0] with β hb using (error_bound hb).2

end

end DFT.Lattice.Bridge.SquareCooling
