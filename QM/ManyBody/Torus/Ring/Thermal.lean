/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import QM.ManyBody.Torus.Ring.Flux

/-!
# Free one-particle Gibbs ensemble on the unit ring

At zero flux, mode `k` has energy `(2πk)²`. The spectral heat trace is the sum
of its Boltzmann factors over all integer modes.

## Main results

* `hasSum_freeHeatTrace` and `freeHeatTrace_pos` give convergence and positivity.
* `hasSum_freeGibbsWeight` normalizes the ensemble and `freeGibbsDensity_eq_one`
  gives its density at every point of the ring.
-/

public section

namespace QM.ManyBody.Torus.Ring

open AddCircle Real

/-- The free one-particle partition function in the Fourier basis. -/
@[expose] noncomputable def freeHeatTrace (β : ℝ) : ℝ :=
  ∑' k : ℤ, exp (-β * fluxModeEnergy 0 k)

/-- The free heat trace converges at every positive inverse temperature. -/
theorem hasSum_freeHeatTrace {β : ℝ} (hβ : 0 < β) :
    HasSum (fun k : ℤ ↦ exp (-β * fluxModeEnergy 0 k)) (freeHeatTrace β) := by
  have hc : -β * (4 * π ^ 2) < 0 :=
    mul_neg_of_neg_of_pos (neg_lt_zero.mpr hβ) (by positivity)
  have hs := summable_exp_nat_mul_of_ge hc (f := fun n ↦ (n : ℝ) ^ 2)
    (fun n ↦ by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n)
  apply Summable.hasSum
  apply summable_int_iff_summable_nat_and_neg.mpr
  have hE (k : ℤ) : fluxModeEnergy 0 k = (4 * π ^ 2) * k ^ 2 := by
    rw [fluxModeEnergy_zero_flux]
    ring
  simpa only [hE, Int.cast_neg, neg_sq, Int.cast_natCast, mul_assoc] using And.intro hs hs

/-- Strict positivity ensures the Fourier-mode probabilities are well defined. -/
theorem freeHeatTrace_pos {β : ℝ} (hβ : 0 < β) : 0 < freeHeatTrace β :=
  (hasSum_freeHeatTrace hβ).summable.tsum_pos (fun _ ↦ exp_nonneg _) 0 (exp_pos _)

/-- Probability of Fourier mode `k` in the free canonical ensemble. -/
@[expose] noncomputable def freeGibbsWeight (β : ℝ) (k : ℤ) : ℝ :=
  exp (-β * fluxModeEnergy 0 k) / freeHeatTrace β

theorem freeGibbsWeight_pos {β : ℝ} (hβ : 0 < β) (k : ℤ) : 0 < freeGibbsWeight β k :=
  div_pos (exp_pos _) (freeHeatTrace_pos hβ)

theorem hasSum_freeGibbsWeight {β : ℝ} (hβ : 0 < β) : HasSum (freeGibbsWeight β) 1 := by
  unfold freeGibbsWeight
  simpa only [div_self (freeHeatTrace_pos hβ).ne'] using
    (hasSum_freeHeatTrace hβ).div_const (freeHeatTrace β)

/-- The position density of the free Gibbs ensemble is one at every point. -/
theorem freeGibbsDensity_eq_one {β : ℝ} (hβ : 0 < β) (x : AddCircle (1 : ℝ)) :
    ∑' k : ℤ, freeGibbsWeight β k * ‖fourier k x‖ ^ 2 = 1 := by
  simpa only [planeWave_density, mul_one] using (hasSum_freeGibbsWeight hβ).tsum_eq

end QM.ManyBody.Torus.Ring
