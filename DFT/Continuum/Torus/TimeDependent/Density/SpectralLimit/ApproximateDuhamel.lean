/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.SpectralLimit.ApproximateEquation
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.Duhamel

/-!
# The finite spectral solutions in Duhamel form

## Main results

Each projected trajectory satisfies the full-sector Duhamel formula with the projected
one-body forcing. The statement is (statement pending approval).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Set Filter Topology MeasureTheory
open scoped lp

variable {N D : ℕ} [NeZero N] {fermionic : Bool} {Vee : Fn D}
variable {ι : Type} (b : HilbertBasis ι ℂ (exchangeSector N D fermionic)) (E : ι → ℝ)
variable (hf : ∀ L : ℝ, {i | E i ≤ L}.Finite)
variable (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)

local notation3 "S" => ↥(exchangeSector N D fermionic)

set_option maxHeartbeats 1200000 in -- Work through both nested Hilbert subtypes.
include he in
/-- The same spectral subsequence obeys Duhamel's formula with its projected physical forcing. -/
theorem spectral_approximate_duhamel (hD : D ≤ 3) (hv : VeeAssumption Vee)
    {ρ ρ' ρ'' : ℝ → Fn D} {T τ B c : ℝ} {x₀ : S} (data : DensityData N fermionic
      x₀.val ρ ρ' ρ'' T c) (hτ : τ ∈ Ioc 0 T) {L : ℕ → ℝ}
    {ψ : (n : ℕ) → ℝ → (b.energyProjection E hf (L n)).range} {x : ℝ → S}
    (d : SpectralLimitData b E hf Vee ρ ρ' ρ'' T τ B x₀ L ψ x) (n : ℕ) :
    let F := fun t => sectorPotentialAction
      (nxU Vee ρ ρ' ρ'' T t (ψ n t).val.val) (ψ n t).val
    let P := b.energyProjection E hf (L n)
    ContinuousOn (fun t => P (F t)) (Icc 0 τ) ∧ ∀ t ∈ Icc 0 τ,
      (ψ n t).val = b.spectralEvolution E t (ψ n 0).val -
        I • ∫ s in (0 : ℝ)..t, b.spectralEvolution E (t - s) (P (F s)) := by
  let F (t : ℝ) := sectorPotentialAction (nxU Vee ρ ρ' ρ'' T t (ψ n t).val.val) (ψ n t).val
  let P := b.energyProjection E hf (L n)
  let H (t : ℝ) := (spectralGraphOperator b E hf (L n) he hv 0 (ψ n t)).val
  obtain ⟨hc, _, hH, hd⟩ := spectral_approximate_ode b E hf he hD hv data hτ d n
  exact ⟨hc, (spectral_duhamel_iff b E he hv hτ.1.le (ψ n 0).val (fun t => (ψ n t).val)
    H (fun t => P (F t)) hc (fun t ht => ⟨(d.approx_h2 n t ht).1, hH t⟩)).1 ⟨rfl, hd⟩⟩

end DFT.Continuum.Torus.TimeDependent.Density
