/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Thermal.Minimum

/-!
# Duality and constrained search at Gibbs densities

## Main results

* `RingSpectrum.gibbs_density_duality` identifies the thermal Lieb supremum and the
  constrained Helmholtz minimum at the density of every physical Gibbs state.
-/

noncomputable section

namespace DFT.Continuum.Torus.Thermal

open Set Real ForMathlib SturmLiouville DFT.Continuum.Line.GroundState DFT.Continuum.Torus.GroundState

variable {n : ℕ}

def thermalLieb (W : RingInteraction n) (β : ℝ) (ρ : periodicSpace) : EReal :=
  ⨆ w : RingDual, ((variationalFreeEnergy W β w - w ρ : ℝ) : EReal)

theorem thermalLieb_at_positive (W : RingInteraction n) {β : ℝ} (hβ : 0 < β)
    (ρ : periodicSpace) (hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE ρ.val t)
    (hm : ringIntegral ρ = (n + 1 : ℕ)) :
    ∃ v : RingDual, v ringOne = 0 ∧
      thermalLieb W β ρ = ((variationalFreeEnergy W β v - v ρ : ℝ) : EReal) := by
  obtain ⟨v,h0,h⟩ := thermal_dual_attainment W hβ ρ hpos hm
  exact ⟨v,h0,le_antisymm (iSup_le (fun w => EReal.coe_le_coe_iff.mpr (h.2 (mem_range_self w))))
    (le_iSup (fun w : RingDual => ((variationalFreeEnergy W β w - w ρ : ℝ) : EReal)) v)⟩

namespace RingSpectrum

variable {W : RingInteraction n} {v : RingDual} (s : RingSpectrum W v)

theorem gibbs_density_duality {β : ℝ} (hβ : 0 < β) :
    let Γ := s.gibbs_ensemble hβ
    let ρ := Γ.density
    thermalLieb W β ρ = ((ensembleFreeEnergy W β Γ : ℝ) : EReal) ∧
      IsLeast {q | ∃ Δ : FormEnsemble n, Δ.density = ρ ∧ ensembleFreeEnergy W β Δ = q}
        (ensembleFreeEnergy W β Γ) := by
  let Γ := s.gibbs_ensemble hβ
  have he : ensembleFreeEnergy W β Γ + v Γ.density = variationalFreeEnergy W β v :=
    (s.gibbs_helmholtz hβ).trans (s.variationalFreeEnergy_eq hβ).symm
  have lower (w : RingDual) (Δ : FormEnsemble n) :
      variationalFreeEnergy W β w ≤ ensembleFreeEnergy W β Δ + w Δ.density :=
    ciInf_le (ensemble_free_energy_bdd W w hβ) Δ
  constructor
  · apply le_antisymm
    · apply iSup_le
      intro w
      exact EReal.coe_le_coe_iff.mpr (by linarith [lower w Γ])
    · have h := le_iSup (fun w : RingDual =>
        ((variationalFreeEnergy W β w - w Γ.density : ℝ) : EReal)) v
      rwa [← he, add_sub_cancel_right] at h
  · refine ⟨⟨Γ,rfl,rfl⟩,?_⟩
    rintro _ ⟨Δ,hρ,rfl⟩
    have H := lower v Δ
    rw [hρ, ← he] at H
    exact (add_le_add_iff_right _).mp H

end RingSpectrum

end DFT.Continuum.Torus.Thermal
