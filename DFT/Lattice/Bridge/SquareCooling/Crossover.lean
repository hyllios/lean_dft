/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.SquareCooling.Paths

/-!
# Approaching an endpoint on the thermal scale

The first-order displacement of the field in units of temperature
determines the limiting mixture at either end of the segment.

## Main results

* `crossing_weight` gives the limiting ratio of the two low Gibbs weights.
* `crossover` gives the four occupations for this ratio.
-/

namespace DFT.Lattice.Bridge.SquareCooling

noncomputable section
open Real Matrix Filter Topology
open DFT.Lattice.HK DFT.Lattice.KohnSham.Thermal Square
open Ensemble.SquareGOK (radius radius_pos radius_sq)

lemma radius_slope (a b : ℝ) :
    radius b - radius a = (b - a) * ((b + a) / (radius b + radius a)) := by
  rw [← mul_div_assoc, eq_div_iff (add_pos (radius_pos b) (radius_pos a)).ne']
  nlinarith [radius_sq a, radius_sq b]

variable {f : ℝ → ℝ} {a c : ℝ}

theorem crossing_weight (ha : |a| = 3 / 4) (hf : Tendsto f atTop (𝓝 a))
    (hc : Tendsto (fun β => β * (f β - a)) atTop (𝓝 c)) :
    Tendsto (fun β => decay β (radius (3 / 4) - radius (f β)))
      atTop (𝓝 (exp (2 * c * ratio a))) := by
  have he : radius a = radius (3 / 4) := by
    rw [central]
    nlinarith [radius_pos a, sq_abs a, radius_sq a]
  have hr : Continuous radius := by unfold radius; fun_prop
  have hq := (hf.add_const a).div (((hr.tendsto a).comp hf).add_const (radius a))
    (add_pos (radius_pos a) (radius_pos a)).ne'
  rw [show (a + a) / (radius a + radius a) = ratio a by
    rw [← two_mul, ← two_mul, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    rfl] at hq
  have hl := (Real.continuous_exp.tendsto _).comp ((hc.const_mul 2).mul hq)
  refine hl.congr fun β => ?_
  change exp (2 * (β * (f β - a)) * ((f β + a) / (radius (f β) + radius a))) =
    exp (-2 * β * (radius (3 / 4) - radius (f β)))
  rw [← he, ← neg_sub (radius (f β)) (radius a), radius_slope]
  congr 1
  ring

theorem crossover (ha : |a| = 3 / 4) (hf : Tendsto f atTop (𝓝 a))
    (hc : Tendsto (fun β => β * (f β - a)) atTop (𝓝 c)) :
    let w := exp (2 * c * ratio a)
    Tendsto (fun β => density squareInternal β (field (3 / 4) (f β))) atTop
      (𝓝 (profile ((3 / 5) / (1 + w)) (w * (ratio a / (1 + w))))) := by
  obtain ⟨hl, hr⟩ := coordinates hf (exp_pos _).le (crossing_weight ha hf hc)
  rw [at_center] at hl
  exact (profile_limit hl hr).congr fun β => (formula _ _ _).symm

end

end DFT.Lattice.Bridge.SquareCooling
