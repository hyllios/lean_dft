/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.Channels.ContinuumUpper
import QM.Dispersion.HydrogenPair

/-!
# Dual bounds for the physical hydrogen London coefficient

A uniform upper bound for the variational functional on compact Schwartz
tests bounds the physical matrix element. The radial arithmetic below
evaluates the cost of splitting the residual evenly between the two angular
derivatives.
-/

namespace QM.Dispersion
open QuantumMechanics MeasureTheory SchwartzMap
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "S" => Space (2*3)

/-- It suffices to certify an upper bound on all compact response tests. -/
theorem continuumLondonCoefficient_le_of_compact {n : E} (hn : ‖n‖=1) {K : ℝ}
    (h : ∀ f : 𝓢(S,ℂ), HasCompactSupport (⇑f) → -responseTrialCoefficient hn f ≤ K) :
    continuumLondonCoefficient hn ≤ K := by
  by_contra! hK
  obtain ⟨f,hf,_,hq⟩ := exists_response_trial_coefficient hn (sub_pos.mpr hK)
  linarith only [(abs_lt.mp hq).2,h f hf]

namespace HydrogenPair

/-- Multiply a polynomial amplitude by powers of the two scaled radii. -/
def radialPowers (i j : ℕ) (p : Poly) : Poly :=
  p.map fun a => { a with left := a.left+i, right := a.right+j }

theorem amplitude_radialPowers (i j : ℕ) (p : Poly) (x : ℝ × ℝ) :
    amplitude (radialPowers i j p) x = x.1^i*x.2^j*amplitude p x := by
  have eq (a : Term) :
      ({ a with left := a.left+i, right := a.right+j } : Term).value x =
        x.1^i*x.2^j*a.value x := by simp only [Term.value,pow_add]; ring
  simp only [amplitude,radialPowers,List.map_map,Function.comp_def,eq,List.sum_map_mul_left]
  ring

/-- Both weighted residual moments are actual integrals in the radial measure. -/
theorem weighted_residual_moment (i j : ℕ) :
    (2/3:ℝ)*(∫ x : ℝ × ℝ, x.1^i*x.2^j*(amplitude residual x)^2*(radialWeight x.1*radialWeight x.2)
      ∂(volume.restrict (Set.Ioi (0:ℝ))).prod (volume.restrict (Set.Ioi (0:ℝ)))) =
      (pairing (radialPowers i j residual) residual : ℝ) := by
  rw [← integral_amplitude_mul]
  apply congrArg (fun z : ℝ => (2/3:ℝ)*z)
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  rw [amplitude_radialPowers]
  ring

/-- The angular flux correction costs one sixteenth of the sum of the two
second radial moments of the squared residual, in the scaled coordinates. -/
def angularDualCost : ℚ := pairing source trial +
  (pairing (radialPowers 2 0 residual) residual + pairing (radialPowers 0 2 residual) residual)/16

theorem angularDualCost_exact :
    angularDualCost = 16102466193941/2477527557792 ∧ angularDualCost < 650/100 := by
  have h : angularDualCost = 16102466193941/2477527557792 := by decide +kernel
  exact ⟨h,by rw [h]; norm_num⟩

end HydrogenPair
end QM.Dispersion
