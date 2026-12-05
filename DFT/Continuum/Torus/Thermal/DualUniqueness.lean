/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Thermal.Gauge

/-!
# Uniqueness of maximizing thermal potentials

## Main results

* `thermal_maximum_unique` proves that two gauge-fixed maximizers for the same
  target density coincide, using the Gibbs state of the midpoint potential.
-/

noncomputable section

namespace DFT.Continuum.Torus.Thermal

open Set DFT.Continuum.Torus.GroundState

variable {n : ℕ} (W : RingInteraction n) {β : ℝ}

abbrev ThermalMaximizes (β : ℝ) (ρ : periodicSpace) (v : RingDual) :=
  IsGreatest (range fun w : RingDual => variationalFreeEnergy W β w - w ρ)
    (variationalFreeEnergy W β v - v ρ)

theorem thermal_maximum_unique (hβ : 0 < β) (ρ : periodicSpace) {v w : RingDual}
    (hv : ThermalMaximizes W β ρ v) (hw : ThermalMaximizes W β ρ w)
    (hv0 : v ringOne = 0) (hw0 : w ringOne = 0) : v = w := by
  let m := (1/2 : ℝ) • (v + w)
  let A := variationalFreeEnergy W β
  let Γ := (ringSpectrum W m).gibbs_ensemble hβ
  let F := ensembleFreeEnergy W β Γ
  have mid : F + m Γ.density = A m := ((ringSpectrum W m).gibbs_helmholtz hβ).trans
    ((ringSpectrum W m).variationalFreeEnergy_eq hβ).symm
  have lo (a : RingDual) : A a ≤ F + a Γ.density := ciInf_le (ensemble_free_energy_bdd W a hβ) Γ
  have maxv : A m - m ρ ≤ A v - v ρ := hv.2 (mem_range_self m)
  have both : A v - v ρ = A w - w ρ := hv.unique hw
  have midval (x : periodicSpace) : m x = (v x + w x) / 2 := by simp [m]; ring
  rw [midval] at mid maxv
  have eqv : F + v Γ.density = A v := by linarith [lo v,lo w]
  have eqw : F + w Γ.density = A w := by linarith [lo v,lo w]
  let s := ringSpectrum W v
  let t := ringSpectrum W w
  have geq : s.gibbs β = t.gibbs β := (s.gibbs_unique hβ Γ (eqv.trans
    (s.variationalFreeEnergy_eq hβ))).symm.trans (t.gibbs_unique hβ Γ (eqw.trans
    (t.variationalFreeEnergy_eq hβ)))
  obtain ⟨c,hc⟩ := s.gauge_of_same_gibbs t hβ geq
  have eq := congrArg (fun z : RingDual => z ringOne) hc
  change w ringOne - v ringOne = c * ringIntegral ringOne at eq
  rw [hw0,hv0,ringIntegral_one] at eq
  have : c = 0 := by linarith
  exact (sub_eq_zero.mp (by simpa [this] using hc)).symm

end DFT.Continuum.Torus.Thermal
