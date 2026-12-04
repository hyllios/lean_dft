/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.SpectralLimit.Agreement
import DFT.Continuum.Torus.TimeDependent.Density.SpectralLimit.StrongLimit

/-!
# Removal of the Hamiltonian spectral cutoff

Lemma 3.9 of Lauritsen–Lewin–Oldenburg (arXiv:2611.22942).

## Main results

* `paper_lemma_3_9` removes the physical energy cutoff, proves the Duhamel formula and identifies
  the limiting strong solution. The statement is (statement pending approval).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Set Filter MeasureTheory Topology

variable {N D : ℕ} [NeZero N] {fermionic : Bool} {Vee : Fn D}
variable {ι : Type} (b : HilbertBasis ι ℂ (exchangeSector N D fermionic)) (E : ι → ℝ)
variable (hf : ∀ L : ℝ, {i | E i ≤ L}.Finite)
variable (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)

local notation3 "S" => ↥(exchangeSector N D fermionic)

include he in
/-- Lemma 3.9 on the true spectral projections. The cofinal normalized solutions converge
uniformly in H¹₁. The limit solves (3.12) in C⁰H² ∩ C¹L² with the printed potential bounds.
It agrees with any solution furnished by nonlinear existence wherever both are defined. -/
theorem paper_lemma_3_9 (hD : D ≤ 3) (hv : VeeAssumption Vee)
    {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ} (x₀ : S)
    (data : DensityData N fermionic x₀.val ρ ρ' ρ'' T c) :
    ∃ τ ∈ Ioc 0 T, ∃ B ≥ 0, ∃ (L : ℕ → ℝ)
      (ψ : (n : ℕ) → ℝ → (b.energyProjection E hf (L n)).range) (x : ℝ → S),
      let Φ := fun t => ((x t).val : Wf N D)
      let V := fun t => nxV Vee ρ ρ'' t (Φ t)
      let W := nlsPot V ρ' Φ
      SpectralLimitData b E hf Vee ρ ρ' ρ'' T τ B x₀ L ψ x ∧
      IsNLS Vee ρ ρ' ρ'' x₀.val τ Φ V ∧ BddHs 1 W τ ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 τ), MemHs 2 (W t)) ∧
      IntervalIntegrable (fun t => normHsSq 2 (W t)) volume 0 τ ∧
      (∀ t ∈ Icc 0 τ, x t = b.spectralEvolution E t x₀ -
        I • ∫ s in (0 : ℝ)..t, b.spectralEvolution E (t - s) (sectorPotentialAction (W s) (x s))) ∧
      (∀ θ ∈ Ioc 0 T, ∀ (y : ℝ → Wf N D) (v : ℝ → Fn D),
        IsNLS Vee ρ ρ' ρ'' x₀.val θ y v → ∀ t ∈ Icc 0 (min τ θ), Φ t = y t) := by
  obtain ⟨τ, hτ, B, hB, L, ψ, x, d⟩ := spectral_compactness b E hf he hD hv x₀ data
  have hp := d.potential he hD hv hτ data
  have hn := d.strong_solution he hD hv hτ data
  exact ⟨τ, hτ, B, hB, L, ψ, x, d, hn, hp.bounded, hp.ae_h2, hp.integrable,
    d.mild he hD hv hτ data, fun θ hθ y v hy t ht =>
      (spectral_solution_agreement hD hv data hτ hθ hn hy t ht).1⟩

end DFT.Continuum.Torus.TimeDependent.Density
