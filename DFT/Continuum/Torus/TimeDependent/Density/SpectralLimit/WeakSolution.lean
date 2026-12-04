/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.SpectralLimit.Agreement
import DFT.Continuum.Torus.TimeDependent.Density.SpectralLimit.StrongLimit
import DFT.Continuum.Torus.TimeDependent.Density.SpectralLimit.WeakPotential
import DFT.Continuum.Torus.TimeDependent.Density.SpectralLimit.WeakPassage
import DFT.Continuum.Torus.TimeDependent.Density.SpectralLimit.WeakDuhamel

/-!
# Lemma 3.9 by the weak equation

## Main results

* `paper_lemma_3_9_weak` obtains a strong solution by testing the weak equation with backward
  free orbits. Statement pending approval.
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

/-- Weak convergence and identification of the physical self-consistent potentials in
the Hilbert space of square-integrable H² curves, with the lower-semicontinuity bound. -/
def SpectralWeakPotentialWitness (τ B : ℝ) (A : ℕ → ℝ → Fn D) (W : ℝ → Fn D) : Prop :=
  let μ := volume.restrict (Icc (0 : ℝ) τ)
  ∃ (u : ℕ → Lp (ℓ²(Mom D, ℂ)) 2 μ) (φ : ℕ → ℕ) (v : Lp (ℓ²(Mom D, ℂ)) 2 μ),
    StrictMono φ ∧
    (∀ n, ∀ᵐ t ∂μ, ∀ q, (u n t) q = (√(1 + kSq q ^ 2) : ℂ) * A n t q) ∧
    (∀ z, Tendsto (fun n => inner ℂ (u (φ n)) z) atTop (𝓝 (inner ℂ v z))) ∧
    (∀ᵐ t ∂μ, ∀ q, v t q = (√(1 + kSq q ^ 2) : ℂ) * W t q) ∧
    ‖v‖ ^ 2 ≤ B

include he in
/-- Lemma 3.9 on the true spectral projections. The cofinal normalized solutions converge
uniformly in H¹₁. The limit solves (3.12) in C⁰H² ∩ C¹L² with the printed potential bounds.
It agrees with any solution furnished by nonlinear existence wherever both are defined. -/
theorem paper_lemma_3_9_weak (hD : D ≤ 3) (hv : VeeAssumption Vee)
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
      SpectralWeakEquation Vee τ x₀ x (fun s => sectorPotentialAction (W s) (x s)) ∧
      SpectralWeakPotentialWitness τ B (fun n t => nxU Vee ρ ρ' ρ'' T t (ψ n t).val.val) W ∧
      (∫ t in (0 : ℝ)..τ, normHsSq 2 (W t)) ≤ B ∧
      (∀ θ ∈ Ioc 0 T, ∀ (y : ℝ → Wf N D) (v : ℝ → Fn D),
        IsNLS Vee ρ ρ' ρ'' x₀.val θ y v → ∀ t ∈ Icc 0 (min τ θ), Φ t = y t) := by
  obtain ⟨τ, hτ, B, hB, L, ψ, x, d⟩ := spectral_compactness b E hf he hD hv x₀ data
  let V := fun t => nxV Vee ρ ρ'' t (x t).val
  let W := nlsPot V ρ' fun t => (x t).val
  let F := fun t => sectorPotentialAction (W t) (x t)
  obtain ⟨u, φ, v, hφ, hu, hweak, hid, hnorm⟩ := d.weak_potential he hD hv hτ data
  have hpot := weak_potential_H2_bound (W := W) hτ.1.le v hid hnorm
  have hW := And.intro hpot.1 hpot.2.1
  have hforce := d.forcing_of_H2 he hD hv hτ data hW
  have heq := d.weak_equation he hD hv hτ data
  have hm := spectral_mild_of_weak_equation b E he hv x₀ x F hforce.1 heq
  have hsol := d.strong_solution_of_mild he hD hv hτ data hW hm
  have hp := d.potential he hD hv hτ data
  exact ⟨τ, hτ, B, hB, L, ψ, x, d, hsol, hp.bounded, hpot.1, hpot.2.1, hm, heq,
    ⟨u, φ, v, hφ, hu, hweak, hid, hnorm⟩, hpot.2.2, fun θ hθ y v hy t ht =>
      (spectral_solution_agreement hD hv data hτ hθ hsol hy t ht).1⟩

end DFT.Continuum.Torus.TimeDependent.Density
