/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.General.Inversion.Dissociation.Hydrogen
import QM.Dispersion.SingletTrial
import QM.Dispersion.MolecularLowerBound

/-!
# Energy convergence can coexist with an empty bond

The existing exchange-symmetric correlated hydrogen trial has disjoint
localized supports. It captures the dissociation energy while missing the
density throughout the central region.

## Main results

* `trial_empty` evaluates its marginal between the supports.
* `energy_and_density` compares the energy and relative density errors.
-/

namespace DFT.Continuum.General.Inversion.Dissociation

open QM.Dispersion QM.Schrodinger.Kato QM.Schrodinger.HVZ MeasureTheory Filter Topology
noncomputable section

/-- Spin-summed marginal in the translated electron coordinates of the trial. -/
def trialDensity (R : ℝ) (n x : R3) :=
  2 * (∫ y : R3, singletOrbital R n (x,y) ^ 2) / (∫ p, singletOrbital R n p ^ 2)

def trialShift (R : ℝ) (n : R3) :=
  (∫ p, singletMolecularForm R n p) / (∫ p, singletOrbital R n p ^ 2)

theorem trial_empty {R : ℝ} (hR : 0 < R) (n x : R3)
    (hx : R / 4 ≤ ‖x‖) (hy : R / 4 ≤ ‖x - R • n‖) :
    trialDensity R n x = 0 := by
  have he (y : R3) : singletOrbital R n (x,y) = 0 := by
    simp [singletOrbital, Function.uncurry, exchangeElectrons, correlatedOrbital,
      localizedDipoleOrbital, hydrogenProduct, localizedSlater, hydrogenCutoff_zero hR hx,
      hydrogenCutoff_zero hR hy]
  simp [trialDensity, he]

lemma trial_limit {n : R3} (hn : ‖n‖ = 1) :
    Tendsto (fun R => trialShift R n) atTop (𝓝 0) := by
  have h := (tendsto_singlet_molecular_quotient hn).div_atTop
    (tendsto_pow_atTop (by decide : 6 ≠ 0))
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  unfold trialShift
  rw [div_right_comm, mul_div_cancel_left₀ _ (pow_ne_zero _ hR.ne')]

/-- Comparison with the exact molecular threshold says nothing by itself
about the midpoint relative error. The energies here include nuclear repulsion. -/
theorem energy_and_density {n : R3} (hn : ‖n‖ = 1) :
    Tendsto (fun R : ℝ => (-1 + trialShift R n) -
      (molEnergy 2 ![0,R • n] (fun _ => 1) + 1/R)) atTop (𝓝 0) ∧
    ∀ᶠ R : ℝ in atTop, 0 < (∫ p, singletOrbital R n p ^ 2) ∧
      let x := (R/2) • n
      let ρ := density (reference (R • n)) x
      0 < ρ ∧ |trialDensity R n x / ρ - 1| = 1 := by
  constructor
  · simpa using ((trial_limit hn).const_add (-1)).sub (tendsto_hydrogen_dissociation hn)
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_singlet_quotient_lt hn] with R hR he
  let x := (R/2) • n
  have hx : ‖x‖ = R/2 := by simp [x, norm_smul, hn, abs_of_pos hR]
  have hy : x - R • n = -x := by unfold x; module
  have hz := trial_empty hR n x (by rw [hx]; linarith) (by rw [hy, norm_neg, hx]; linarith)
  refine ⟨he.1, ?_, ?_⟩
  · change 0 < density (combined (Cusp.orbital 1) (atom (R • n))) x
    rw [combined_density]
    have := atom_positive x
    positivity
  · simp only [x] at hz
    simp [hz]

end

end DFT.Continuum.General.Inversion.Dissociation
