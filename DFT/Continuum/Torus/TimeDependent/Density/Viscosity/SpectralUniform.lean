/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.UniformBounds
import DFT.Continuum.Torus.TimeDependent.Density.Viscosity.SpectralODE
import DFT.Continuum.Torus.TimeDependent.Density.Viscosity.Rates

/-!
# Common-time bounds for positive-viscosity spectral solutions

## Main results

* `viscosity_spectral_uniform` supplies all five estimates on an interval
  independent of the spectral energy cutoff, for every ν>0.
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

local notation3 "Cutoff" L => ↥(b.energyProjection E hf L).range

include he in
private theorem potential_integrable (hD : D ≤ 3) (hv : VeeAssumption Vee)
    {Ψ₀ : Wf N D} (data : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c)
    {ν : ℝ} (hν : 0 < ν) (L : ℝ) (ψ : ℝ → Cutoff L) (hc : ContinuousOn ψ (Icc 0 T))
    (hn : ∀ t ∈ Icc 0 T, ‖ψ t‖ = 1) :
    IntervalIntegrable (fun t => normHsSq 2 (nxUViscosity ν Vee ρ ρ' ρ'' T t (ψ t).val.val))
      volume 0 T := by
  obtain ⟨A, hA, ha⟩ := spectral_current_control b E hf L he hD hv
  obtain ⟨M, hM, hband⟩ := spectral_symbol_cutoff b E hf L he hv
  let G (t : ℝ) (x : Cutoff L) := nxUViscosity ν Vee ρ ρ' ρ'' T t x.val.val
  let j (x : Cutoff L) := divCurrent x.val.val
  obtain ⟨hm, _, hlip, _, htime⟩ := viscosity_spectral_field b E hf he ν hD hv data L
  obtain ⟨K, hK, hk⟩ := hlip 1
  obtain ⟨B, hB, hr⟩ := viscosity_spectral_rates hD hv data hν 0 le_rfl
  have hA12 (t : ℝ) (ht : t ∈ Icc 0 T) : normH12Sq (ψ t).val.val ≤ A := by
    simpa only [hn t ht, one_pow, mul_one] using (ha (ψ t)).2.2.1
  have hAj (t : ℝ) (ht : t ∈ Icc 0 T) : normHsSq 2 (j (ψ t)) ≤ A := by
    simpa only [hn t ht, one_pow, mul_one] using (ha (ψ t)).2.2.2.2
  have hdiff (t : ℝ) (ht : t ∈ Icc 0 T) :
      Tendsto (fun s => ‖ψ s - ψ t‖ ^ 2) (𝓝[Icc 0 T] t) (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0)] using
      (tendsto_iff_norm_sub_tendsto_zero.mp (hc t ht)).pow 2
  apply potential_H2_integrable_of_bounded data.T_pos.le _ (fun t _ => (hm t (ψ t)).memL2) _
    (B * ((1+A)^2 + ν*A)) ?_
  · intro t ht
    have h1 := ((hdiff t ht).const_mul (2*K)).add
      (((htime (ψ t) t).mono_left nhdsWithin_le_nhds).const_mul 2)
    simp only [mul_zero, add_zero] at h1
    refine squeeze_zero' (Eventually.of_forall fun _ => tsum_nonneg fun _ => sq_nonneg _) ?_ h1
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hv1 := hk s (ψ s) (ψ t) (hn s hs).le (hn t ht).le
    have hv2 := nx_normL2Sq_sub_le
      (qb_memL2_sub (hm s (ψ s)).memL2 (hm s (ψ t)).memL2)
      (qb_memL2_sub (hm s (ψ t)).memL2 (hm t (ψ t)).memL2)
    exact hv2.trans (by linarith)
  · intro t ht
    have hs := ha (ψ t)
    have h := (hr t ht M hM _ hs.1 hs.2.1 (ψ t).val.prop hs.2.2.2.1 ((hband _).2)).2.1
    change normHsSq 2 (nxUViscosity ν Vee ρ ρ' ρ'' T t (ψ t).val.val) ≤ _
    rw [nxUViscosity, nx_clamp_of_mem ht]
    apply h.trans
    have hR : 0 ≤ 1 + normH12Sq (ψ t).val.val := by linarith [normH12Sq_nonneg' hs.2.1]
    have hh := pow_le_pow_left₀ hR (add_le_add le_rfl (hA12 t ht)) 2
    exact mul_le_mul_of_nonneg_left (add_le_add hh (mul_le_mul_of_nonneg_left (hAj t ht) hν.le))
      (by linarith)

include he in
/-- Continuous-time spectral solutions obey the uniform prelimit estimates
on a common interval for every positive viscosity. -/
theorem viscosity_spectral_uniform {ν : ℝ} (hν : 0 < ν) (hD : D ≤ 3) (hv : VeeAssumption Vee)
    (Ψ₀ : exchangeSector N D fermionic) (data : DensityData N fermionic Ψ₀.val ρ ρ' ρ'' T c) :
    ∃ T' ∈ Ioc 0 T, ∃ C ≥ 0, ∀ L > (0 : ℝ), 1 / 2 < ‖b.energyProjection E hf L Ψ₀‖ →
      let X := (b.energyProjection E hf L).range
      let p : X := ⟨b.energyProjection E hf L Ψ₀, Ψ₀, rfl⟩
      ∃ ψ : ℝ → X,
        let Φ := fun t => ((ψ t).val.val : Wf N D)
        let W := fun t => nxUViscosity ν Vee ρ ρ' ρ'' T t (Φ t)
        let F := fun t => spectralLin b E hf L Vee (W t) (ψ t)
        ψ 0 = (‖p‖⁻¹ : ℝ) • p ∧ (∀ t ∈ Icc 0 T, ‖ψ t‖ = 1 ∧
          HasDerivWithinAt ψ (F t) (Icc 0 T) t) ∧ ContinuousOn F (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T', energyTwo Vee 0 (Φ t) ≤ C ∧ normH12Sq (Φ t) ≤ C ∧
          √(normHsSqN 2 (Φ t)) ≤ C ∧ ‖F t‖ ≤ C) ∧
        IntervalIntegrable (fun t => normHsSq 2 (divCurrent (Φ t))) volume 0 T' ∧
        (∫ t in (0 : ℝ)..T', normHsSq 2 (divCurrent (Φ t))) ≤ C ∧
        IntervalIntegrable (fun t => normHsSq 2 (W t)) volume 0 T' ∧
        (∫ t in (0 : ℝ)..T', normHsSq 2 (W t)) ≤ C := by
  refine spectral_uniform_bounds b E hf he hν hD hv Ψ₀ data
    (fun t Φ => nxUViscosity ν Vee ρ ρ' ρ'' T t Φ)
    (fun L => (viscosity_spectral_field b E hf he ν hD hv data L).1)
    (fun K hK => ?_) (fun L hL hp => ?_)
    (fun L ψ hc hn => potential_integrable b E hf he hD hv data hν L ψ hc hn)
  · obtain ⟨A, hA, h⟩ := viscosity_spectral_rates hD hv data hν K hK
    exact ⟨A, hA, fun t ht M hM Φ h1 h2 h3 h4 h5 => by
      simpa only [nxUViscosity, nx_clamp_of_mem ht] using h t ht M hM Φ h1 h2 h3 h4 h5⟩
  · obtain ⟨ψ, h0, hn, ⟨v, hsol, hcont⟩, _⟩ :=
      viscosity_spectral_ode b E hf L he ν hD hv Ψ₀ data hL hp
    have hws t (ht : t ∈ Icc 0 T) : nlsPotViscosity ν v ρ' (fun s => (ψ s).val.val) t =
        nxUViscosity ν Vee ρ ρ' ρ'' T t (ψ t).val.val := by
      have heq := paper_aux_isVPsi_unique hD data ht (hsol t ht).1
        (data.spectralPotential_spec b E hf he hD hv L t ht (ψ t))
      simp only [nxUViscosity, nlsPotViscosity, nx_clamp_of_mem ht, heq]
    exact ⟨ψ, h0, fun t ht => ⟨hn t ht, hws t ht ▸ (hsol t ht).2⟩,
      hcont.congr fun t ht => by simp only [hws t ht]⟩

end DFT.Continuum.Torus.TimeDependent.Density
