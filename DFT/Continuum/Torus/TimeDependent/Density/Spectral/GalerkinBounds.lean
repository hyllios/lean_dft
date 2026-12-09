/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.UniformBounds
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.GalerkinExistence

/-!
# Uniform bounds for the spectral Galerkin solutions

Lemma 3.7 of Lauritsen–Lewin–Oldenburg (arXiv:2611.22942).

## Main results

* `paper_lemma_3_7` gives the five bounds in Lemma 3.7 on a common time interval.
  The statement is (statement pending approval).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set MeasureTheory Filter Topology

variable {N D : ℕ} [NeZero N] {fermionic : Bool} {Vee : Fn D}
variable {ι : Type} (b : HilbertBasis ι ℂ (exchangeSector N D fermionic)) (E : ι → ℝ)
variable (hf : ∀ L : ℝ, {i | E i ≤ L}.Finite)
variable (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)
variable {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ}

include he in
/-- Lemma 3.7, equations (3.7)–(3.11). Each eligible spectral truncation admits the
normalized solution of (3.6) with uniform bounds. Its uniqueness is Lemma 3.6. -/
theorem paper_lemma_3_7 (hD : D ≤ 3) (hv : VeeAssumption Vee)
    (Ψ₀ : exchangeSector N D fermionic) (data : DensityData N fermionic Ψ₀.val ρ ρ' ρ'' T c) :
    ∃ T' ∈ Ioc 0 T, ∃ C ≥ 0, ∀ L > (0 : ℝ), 1 / 2 < ‖b.energyProjection E hf L Ψ₀‖ →
      let X := (b.energyProjection E hf L).range
      let p : X := ⟨b.energyProjection E hf L Ψ₀, Ψ₀, rfl⟩
      ∃ ψ : ℝ → X,
        let Φ := fun t => ((ψ t).val.val : Wf N D)
        let W := fun t => nxU Vee ρ ρ' ρ'' T t (Φ t)
        let F := fun t => spectralLin b E hf L Vee (W t) (ψ t)
        ψ 0 = (‖p‖⁻¹ : ℝ) • p ∧ (∀ t ∈ Icc 0 T, ‖ψ t‖ = 1 ∧
          HasDerivWithinAt ψ (F t) (Icc 0 T) t) ∧ ContinuousOn F (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T', energyTwo Vee 0 (Φ t) ≤ C ∧ normH12Sq (Φ t) ≤ C ∧
          √(normHsSqN 2 (Φ t)) ≤ C ∧ ‖F t‖ ≤ C) ∧
        IntervalIntegrable (fun t => normHsSq 2 (divCurrent (Φ t))) volume 0 T' ∧
        (∫ t in (0 : ℝ)..T', normHsSq 2 (divCurrent (Φ t))) ≤ C ∧
        IntervalIntegrable (fun t => normHsSq 2 (W t)) volume 0 T' ∧
        (∫ t in (0 : ℝ)..T', normHsSq 2 (W t)) ≤ C := by
  refine spectral_uniform_bounds b E hf he one_pos hD hv Ψ₀ data
    (fun t Φ => nxU Vee ρ ρ' ρ'' T t Φ) (data.spectralPotential_props b E hf he hD hv · |>.1)
    (fun K _ => ?_) (fun L hL hp => ?_)
    (fun L ψ hc hn => (data.spectral_time_integrable b E hf L he hD hv ψ hc hn).2)
  · obtain ⟨A, hA, h⟩ := data.spectral_energy_rates hD hv K
    exact ⟨A, hA, fun t ht M hM Φ h1 h2 h3 h4 h5 => by
      simpa only [one_mul] using h t ht M hM Φ h1 h2 h3 h4 h5⟩
  · obtain ⟨ψ, h0, hn, ⟨v, hsol, hcont⟩, _⟩ :=
      paper_lemma_3_6_PiL b E hf L he hD hv Ψ₀ data hL hp
    have hws t (ht : t ∈ Icc 0 T) :
        nlsPot v ρ' (fun s => (ψ s).val.val) t = nxU Vee ρ ρ' ρ'' T t (ψ t).val.val := by
      have heq := paper_aux_isVPsi_unique hD data ht (hsol t ht).1
        (data.spectralPotential_spec b E hf he hD hv L t ht (ψ t))
      simp only [nxU, nlsPot, nx_clamp_of_mem ht, heq]
    exact ⟨ψ, h0, fun t ht => ⟨hn t ht, hws t ht ▸ (hsol t ht).2⟩,
      hcont.congr fun t ht => by simp only [hws t ht]⟩

end DFT.Continuum.Torus.TimeDependent.Density
