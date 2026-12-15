/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.BoseCubic.Box
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.PSeries

/-!
# Saturation bound for the cubic lattice

## Main results

* `heat_bound` bounds the one-dimensional heat integral by two Gaussians.
* `summable_cubes` gives the convergent majorant at zero gap in three dimensions.
-/

namespace DFT.Lattice.Bridge.BoseCloud.Cubic

open QM.ManyBody.BoseMode Filter Topology Set Real
noncomputable section
open MeasureTheory

def kernel (s x : ℝ) := exp (-s * band x)

def heat (s : ℝ) := ∫ x in (0 : ℝ)..1, kernel s x

lemma continuous_kernel (s : ℝ) : Continuous (kernel s) := by
  unfold kernel band
  fun_prop

theorem heat_pos (s : ℝ) : 0 < heat s :=
  intervalIntegral.integral_pos zero_lt_one (continuous_kernel s).continuousOn
    (fun _ _ ↦ (exp_pos _).le) ⟨0, left_mem_Icc.mpr zero_le_one, exp_pos _⟩

private lemma half_bound {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) (hu : x ≤ 1 / 2) :
    kernel s x ≤ exp (-(16 * s) * x ^ 2) := by
  have hh := Real.le_sin_mul (by positivity : 0 ≤ 2 * x) (by linarith)
  rw [show π / 2 * (2 * x) = π * x by ring] at hh
  have ht := pow_le_pow_left₀ (by positivity) hh 2
  unfold kernel band
  apply exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left ht hs.le]

theorem heat_bound {s : ℝ} (hs : 0 < s) :
    heat s ≤ 2 * √(π / (16 * s)) := by
  let f (x : ℝ) := exp (-(16 * s) * x ^ 2)
  have hc : Continuous f := by unfold f; fun_prop
  have hi : IntervalIntegrable f volume 0 1 := hc.intervalIntegrable _ _
  have hj : IntervalIntegrable (fun x ↦ f (1 - x)) volume (0 : ℝ) 1 :=
    (hc.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
  have hb : (∫ x in (0 : ℝ)..1, f x) ≤ √(π / (16 * s)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_gaussian]
    exact setIntegral_le_integral (integrable_exp_neg_mul_sq (by positivity))
      (Eventually.of_forall fun _ ↦ (exp_pos _).le)
  calc
    heat s ≤ ∫ x in (0 : ℝ)..1, f x + f (1 - x) := by
      apply intervalIntegral.integral_mono_on zero_le_one
        ((continuous_kernel s).intervalIntegrable _ _) (hi.add hj)
      intro x hx
      rcases le_total x (1 / 2) with h | h
      · exact le_add_of_le_of_nonneg (half_bound hs hx.1 h) (exp_pos _).le
      · have ht := half_bound hs (sub_nonneg.mpr hx.2) (by linarith)
        rw [kernel, band, mul_one_sub, Real.sin_pi_sub] at ht
        exact le_add_of_nonneg_of_le (exp_pos _).le ht
    _ ≤ _ := by
      rw [intervalIntegral.integral_add hi hj, intervalIntegral.integral_comp_sub_left,
        sub_self, sub_zero, two_mul]
      exact add_le_add hb hb

/-- The positive times in the Bose occupation series. -/
def time (β : ℝ) (m : ℕ) := β * ↑(m + 1)

lemma time_pos {β : ℝ} (hb : 0 < β) (m : ℕ) : 0 < time β m := by
  unfold time
  positivity

theorem summable_cubes {β : ℝ} (hb : 0 < β) :
    Summable fun m : ℕ ↦ heat (time β m) ^ 3 := by
  have hh := (Real.summable_nat_rpow.mpr (by norm_num : -(1 / 2 * (↑(3 : ℕ) : ℝ)) < -1))
  have hs := ((summable_nat_add_iff 1).mpr hh).mul_left ((2 * √(π / (16 * β))) ^ 3)
  refine Summable.of_nonneg_of_le (fun m ↦ pow_nonneg (heat_pos _).le 3) ?_ hs
  intro m
  refine (pow_le_pow_left₀ (heat_pos _).le (heat_bound (time_pos hb m)) 3).trans ?_
  rw [time, ← mul_assoc, div_mul_eq_div_div, Real.sqrt_div (by positivity), mul_div_assoc',
    div_pow, Real.rpow_neg (by positivity), Real.rpow_mul_natCast (by positivity),
    ← Real.sqrt_eq_rpow, div_eq_mul_inv _ (√_ ^ 3)]

end
end DFT.Lattice.Bridge.BoseCloud.Cubic
