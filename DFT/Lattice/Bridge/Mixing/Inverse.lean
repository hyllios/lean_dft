/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Mixing.Levels
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Ground-state inversion on two sites

The energy and imbalance have elementary derivatives. The
inverse covers the entire open physical interval at any
strictly positive hopping.

## Main results

* `bias_iff` gives the inverse on the physical interval.
* `response` computes the differential susceptibility.
-/

namespace DFT.Lattice.Bridge.Mixing

noncomputable section
open Real Filter Topology Propagator

variable {t K b a v x y : ℝ} {p : ℝ → ℝ}

def density (t v : ℝ) := -v / energy t v
def bias (t x : ℝ) := -t * x / √(1 - x ^ 2)
def slope (t v : ℝ) := -(t ^ 2) / energy t v ^ 3

lemma gap_sq (t v : ℝ) : energy t v ^ 2 = t ^ 2 + v ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma gap_derivative (ht : 0 < t) (v : ℝ) :
    HasDerivAt (energy t) (v / energy t v) v := by
  have hh := (((hasDerivAt_id' v).pow 2).const_add (t ^ 2)).sqrt
    (show t ^ 2 + v ^ 2 ≠ 0 by positivity)
  convert hh using 1
  · rfl
  simp only [energy,Pi.pow_apply]
  ring

theorem energy_derivative (ht : 0 < t) (v : ℝ) :
    HasDerivAt (fun x => -energy t x) (density t v) v := by
  rw [density,neg_div]
  exact (gap_derivative ht v).neg

theorem response (ht : 0 < t) (v : ℝ) : HasDerivAt (density t) (slope t v) v := by
  have hp := energy_pos ht v
  have hh := (hasDerivAt_id' v).neg.div (gap_derivative ht v) hp.ne'
  convert hh using 1
  · rfl
  simp only [slope,Pi.neg_apply]
  field_simp
  nlinarith [gap_sq t v]

theorem density_range (ht : 0 < t) (v : ℝ) : |density t v| < 1 := by
  rw [density,abs_div,abs_neg,abs_of_pos (energy_pos ht v),div_lt_one (energy_pos ht v)]
  exact Real.lt_sqrt_of_sq_lt (by nlinarith [sq_abs v])

lemma at_density (ht : 0 < t) (v : ℝ) :
    √(1 - density t v ^ 2) = t / energy t v := by
  have hp := energy_pos ht v
  rw [Real.sqrt_eq_iff_eq_sq (by
      nlinarith [density_range ht v,sq_abs (density t v),abs_nonneg (density t v)])
    (by positivity),density,div_pow,div_pow]
  field_simp
  linarith [gap_sq t v]

lemma at_bias (ht : 0 < t) (hx : |x| < 1) :
    energy t (bias t x) = t / √(1 - x ^ 2) := by
  have hh : 0 < 1 - x ^ 2 := by nlinarith [sq_abs x,abs_nonneg x]
  rw [energy,Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),bias,
    div_pow,div_pow,Real.sq_sqrt hh.le]
  field_simp
  ring

theorem bias_iff (ht : 0 < t) (hx : |x| < 1) : density t v = x ↔ v = bias t x := by
  constructor
  · rintro rfl
    have hp := energy_pos ht v
    rw [bias,at_density ht,density]
    field_simp
  rintro rfl
  have hh : 0 < 1 - x ^ 2 := by nlinarith [sq_abs x,abs_nonneg x]
  rw [density,at_bias ht hx,bias]
  field_simp

end

end DFT.Lattice.Bridge.Mixing
