/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.SquareCooling.Error

/-!
# Selection of the central potential

Invert the coordinate u divided by its radius. Rationalizing
the difference of the two radii also provides exact error
factors for the next order of the thermal expansion.

## Main results

* `fit_limit` selects the field at the center of the support interval.
* `linear_error` transfers a density-coordinate correction to the field.
-/

namespace DFT.Lattice.Bridge.SquareCooling

noncomputable section
open Real Matrix Filter Topology
open DFT.Lattice.HK DFT.Lattice.KohnSham.Thermal Square
open Ensemble.SquareGOK (radius radius_pos radius_sq)

variable {u a β : ℝ}

theorem ratio_limit : Tendsto (fun β => ratio (fit β)) atTop (𝓝 (3 / 5)) := by
  have hh := error_zero.add_const (3 / 5)
  rw [zero_add] at hh
  exact hh.congr fun β => sub_add_cancel _ _

lemma relation (u : ℝ) : (1 - ratio u ^ 2) * radius u ^ 2 = 1 := by
  have hp := radius_pos u
  rw [ratio,div_pow]
  field_simp
  linarith [radius_sq u]

lemma radius_formula (u : ℝ) : radius u = √(1 / (1 - ratio u ^ 2)) := by
  have he : 1 / (1 - ratio u ^ 2) = radius u ^ 2 := by
    rw [div_eq_iff (left_ne_zero_of_mul_eq_one (relation u)),mul_comm,relation]
  rw [he,Real.sqrt_sq (radius_pos u).le]

theorem radius_limit : Tendsto (fun β => radius (fit β)) atTop (𝓝 (5 / 4)) := by
  have he := ((tendsto_const_nhds (x := (1 : ℝ))).div
    ((ratio_limit.pow 2).const_sub 1) (by norm_num)).sqrt
  rw [← show √(1 / (1 - (3 / 5 : ℝ) ^ 2)) = 5 / 4 by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
  exact he.congr fun β => (radius_formula _).symm

lemma recover (u : ℝ) : ratio u * radius u = u :=
  div_mul_cancel₀ _ (radius_pos _).ne'

theorem fit_limit : Tendsto fit atTop (𝓝 (3 / 4)) := by
  have he := ratio_limit.mul radius_limit
  rw [show (3 / 5 : ℝ) * (5 / 4) = 3 / 4 by norm_num] at he
  exact he.congr fun β => recover _

theorem field_limit : Tendsto (fun β => field (fit β) 0) atTop (𝓝 firstField) := by
  have hc : Continuous (fun u => field u 0) := by
    apply continuous_pi
    intro i
    fin_cases i <;> norm_num [field] <;> fun_prop
  have he : field (3 / 4) 0 = firstField := by
    funext i
    fin_cases i <;> norm_num [field,firstField]
  rw [← he]
  exact (hc.tendsto _).comp fit_limit

def factor (u : ℝ) :=
  (ratio u + 3 / 5) * radius u ^ 2 * (25 / 16) / (radius u + 5 / 4)

lemma factor_limit : Tendsto (fun β => factor (fit β)) atTop (𝓝 (75 / 64)) := by
  have he := ((((ratio_limit.add_const (3 / 5)).mul (radius_limit.pow 2)).mul_const
    (25 / 16)).div (radius_limit.add_const (5 / 4)) (by norm_num))
  norm_num at he
  exact he

lemma radius_error (β : ℝ) : radius (fit β) - 5 / 4 = err β * factor (fit β) := by
  have hp := radius_pos (fit β)
  rw [err,factor,← mul_div_assoc,eq_div_iff (by positivity)]
  linear_combination 25/16 * relation (fit β)

theorem linear_error (β : ℝ) :
    fit β - 3 / 4 = err β * (radius (fit β) + 3 / 5 * factor (fit β)) := by
  rw [mul_add,mul_left_comm (err β),← radius_error]
  unfold err
  linarith [recover (fit β)]

end

end DFT.Lattice.Bridge.SquareCooling
