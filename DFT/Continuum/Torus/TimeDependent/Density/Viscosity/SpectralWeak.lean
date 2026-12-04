/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Viscosity.SpectralUniform
import DFT.Continuum.Torus.TimeDependent.Density.Viscosity.LimitPotential
import DFT.Continuum.Torus.TimeDependent.Density.SpectralLimit.FlowWeakSolution

/-!
# Spectral construction at positive viscosity

This constructs the nonlinear evolution from its own finite projections.
The weak equation, Duhamel representation and strong regularity are obtained
before identifying the resulting solution with the unit-viscosity class.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Set Filter MeasureTheory Topology
open scoped lp

variable {N D : ℕ} [NeZero N] {fermionic : Bool} {Vee : Fn D}
variable {ι : Type} (b : HilbertBasis ι ℂ (exchangeSector N D fermionic)) (E : ι → ℝ)
variable (hf : ∀ L : ℝ, {i | E i ≤ L}.Finite)
variable (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)

local notation3 "S" => ↥(exchangeSector N D fermionic)

include he in
/-- Actual positive-viscosity cutoff family and its identified, unique strong limit. -/
theorem viscosity_spectral_weak {ν : ℝ} (hν : 0 < ν) (hD : D ≤ 3) (hv : VeeAssumption Vee)
    {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ} (x₀ : S)
    (data : DensityData N fermionic x₀.val ρ ρ' ρ'' T c) :
    ∃ τ ∈ Ioc 0 T, ∃ B ≥ 0, ∃ (L : ℕ → ℝ)
      (ψ : (n : ℕ) → ℝ → (b.energyProjection E hf (L n)).range) (x : ℝ → S),
      let Φ := fun t => ((x t).val : Wf N D)
      let V := fun t => nxV Vee ρ ρ'' t (Φ t)
      let W := nlsPotViscosity ν V ρ' Φ
      SpectralFlowLimitData b E hf Vee (nxUViscosity ν Vee ρ ρ' ρ'' T) T τ B x₀ L ψ x ∧
      IsSolution Vee W x₀.val τ Φ ∧ IsNLS Vee ρ ρ' ρ'' x₀.val τ Φ V ∧ BddHs 1 W τ ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 τ), MemHs 2 (W t)) ∧
      IntervalIntegrable (fun t => normHsSq 2 (W t)) volume 0 τ ∧
      (∀ t ∈ Icc 0 τ, x t = b.spectralEvolution E t x₀ -
        I • ∫ s in (0 : ℝ)..t, b.spectralEvolution E (t - s) (sectorPotentialAction (W s) (x s))) ∧
      SpectralWeakEquation Vee τ x₀ x (fun s => sectorPotentialAction (W s) (x s)) ∧
      SpectralWeakPotentialWitness τ B (fun n t => nxUViscosity ν Vee ρ ρ' ρ'' T t (ψ n t).val.val) W ∧
      (∫ t in (0 : ℝ)..τ, normHsSq 2 (W t)) ≤ B ∧
      (∀ θ ∈ Ioc 0 T, ∀ (y : ℝ → Wf N D) (v : ℝ → Fn D),
        IsNLS Vee ρ ρ' ρ'' x₀.val θ y v → ∀ t ∈ Icc 0 (min τ θ), Φ t = y t) := by
  classical
  have hsq : ‖x₀.val‖ ^ 2 = normL2SqN x₀.val := by
    simpa [normL2SqN] using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x₀.val
  rw [data.normalized] at hsq
  have hunit : ‖x₀‖ = 1 := by change ‖x₀.val‖ = 1; nlinarith [norm_nonneg x₀.val]
  obtain ⟨τ, hτ, C, hC, hsol⟩ := viscosity_spectral_uniform b E hf he hν hD hv x₀ data
  let G : ℝ → Wf N D → Fn D := nxUViscosity ν Vee ρ ρ' ρ'' T
  obtain ⟨B, hB, L, ψ, x, d⟩ := spectral_flow_compactness b E hf he hD hv hτ hC x₀ hunit G
    (fun L hL hp => by
      obtain ⟨ψ, hi, hd, hc, hb, _, _, hw, hw'⟩ := hsol L hL hp
      exact ⟨ψ, hi, hd, hc, fun t ht => (hb t ht).2, hw, hw'⟩)
  let V := fun t => nxV Vee ρ ρ'' t (x t).val
  let W := nlsPotViscosity ν V ρ' fun t => (x t).val
  obtain ⟨hp, hweak⟩ := viscosity_limit_potential he hD hv hτ data d
  have hG (n : ℕ) (t : ℝ) (_ : t ∈ Icc 0 τ) : MemL2 (G t (ψ n t).val.val) :=
    ((viscosity_spectral_field b E hf he ν hD hv data (L n)).1 t (ψ n t)).memL2
  obtain ⟨heq, hmild, hclass, hstrong⟩ := spectral_flow_weak_solution he hD hv hτ data.mem_H2 d W
    hG hp.uniform (fun t ht => (hp.bounded.choose_spec t ht).1.memL2) hp.continuous
    hp.converge hp.ae_h2 hp.integrable
  have hcommon := (viscosity_solution_iff hD hv data hτ hν hclass (fun t ht => (hp.spec t ht).2)).1
    hstrong
  exact ⟨τ, hτ, B, hB, L, ψ, x, d, hstrong, hcommon, hp.bounded, hp.ae_h2, hp.integrable,
    hmild, heq, hweak, hp.integral_le, fun θ hθ y v hy t ht =>
      (spectral_solution_agreement hD hv data hτ hθ hcommon hy t ht).1⟩

end DFT.Continuum.Torus.TimeDependent.Density
