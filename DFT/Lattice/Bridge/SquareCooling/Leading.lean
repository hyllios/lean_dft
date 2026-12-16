/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.SquareCooling.Center

/-!
# Leading thermal correction to the selected square potential

The shift of the fitted radius times inverse temperature tends
to zero. After multiplying by the exponential of half the inverse
temperature, only one excitation weight survives.

## Main results

* `first_weight` treats the moving excitation gap.
* `leading` gives the coefficient of the field correction.
-/

namespace DFT.Lattice.Bridge.SquareCooling

noncomputable section
open Real Matrix Filter Topology
open DFT.Lattice.HK DFT.Lattice.KohnSham.Thermal Square
open Ensemble.SquareGOK (radius radius_pos radius_sq)

variable {u a β : ℝ}

lemma beta_error : Tendsto (fun β => β * err β) atTop (𝓝 0) := by
  have ht := (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).atTop_mul_const
    (by norm_num : (0 : ℝ) < 1 / 2)
  have he := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ht).const_mul 10
  rw [mul_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with β hb using
      (mul_pos hb (error_bound hb).1).le
  filter_upwards [eventually_gt_atTop 0] with β hb
  refine (mul_le_mul_of_nonneg_left (error_bound hb).2 hb.le).trans (le_of_eq ?_)
  change β * (5 * decay β (1/4)) = 10 * ((β * (1/2)) ^ 1 * exp (-(β * (1/2))))
  unfold decay
  ring

lemma first_weight :
    Tendsto (fun β => exp (β/2) * decay β (radius (fit β) - 1)) atTop (𝓝 1) := by
  have hh := ((beta_error.mul factor_limit).const_mul (-2)).rexp
  rw [zero_mul,mul_zero,Real.exp_zero] at hh
  refine hh.congr fun β => ?_
  rw [decay,← Real.exp_add,mul_assoc β,← radius_error]
  congr 1
  ring

lemma higher {f : ℝ → ℝ} (hf : ∀ β, 0 < β → 1 / 2 ≤ f β) :
    Tendsto (fun β => exp (β/2) * decay β (f β)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds decay_quarter ?_ ?_
  · exact Eventually.of_forall fun β => (mul_pos (exp_pos _) (decay_pos _ _)).le
  filter_upwards [eventually_gt_atTop 0] with β hb
  rw [decay,decay,← Real.exp_add,Real.exp_le_exp]
  nlinarith [hf β hb]

lemma scaled_error : Tendsto (fun β => exp (β/2) * err β) atTop (𝓝 (3 / 5)) := by
  have ha := higher (f := fun β => 2 * radius (fit β)) (fun β hb => by linarith [radius_lower hb])
  have hb := higher (f := fun β => radius (fit β)) (fun β hb => by linarith [radius_lower hb])
  have hc := higher (f := fun β => radius (fit β) + 1) (fun β hb => by linarith [radius_lower hb])
  have he := ((ratio_limit.add_const (3 / 5)).mul ha).add
    ((((hb.const_mul 2).add first_weight).add hc).const_mul (3 / 5))
  norm_num at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0] with β hβ
  rw [error_eq hβ]
  ring

theorem leading :
    Tendsto (fun β => exp (β/2) * (fit β - 3/4)) atTop (𝓝 (75/64)) := by
  have hh := scaled_error.mul (radius_limit.add (factor_limit.const_mul (3 / 5)))
  norm_num at hh
  refine hh.congr fun β => ?_
  rw [linear_error,mul_assoc]

end

end DFT.Lattice.Bridge.SquareCooling
