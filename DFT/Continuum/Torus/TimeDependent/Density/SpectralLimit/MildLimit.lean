/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.SpectralLimit.ApproximateDuhamel
import DFT.Continuum.Torus.TimeDependent.Density.SpectralLimit.ProjectedForcing
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.ForcingGraph

/-!
# The mild equation for the limit of spectral solutions

## Main results

Limit passage in the spectral Duhamel integrals identifies the limiting state. The forcing
is continuous in L² and integrable in the graph domain. Statements are (statement pending approval).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Set Filter MeasureTheory Topology

variable {N D : ℕ} [NeZero N] {fermionic : Bool} {Vee : Fn D}
variable {ι : Type} {b : HilbertBasis ι ℂ (exchangeSector N D fermionic)} {E : ι → ℝ}
variable {hf : ∀ L : ℝ, {i | E i ≤ L}.Finite}

local notation3 "S" => ↥(exchangeSector N D fermionic)

variable (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)
variable (hD : D ≤ 3) (hv : VeeAssumption Vee) {ρ ρ' ρ'' : ℝ → Fn D} {T τ B c : ℝ}
variable (hτ : τ ∈ Ioc 0 T) {x₀ : exchangeSector N D fermionic}
variable (data : DensityData N fermionic x₀.val ρ ρ' ρ'' T c)
variable {L : ℕ → ℝ} {ψ : (n : ℕ) → ℝ → (b.energyProjection E hf (L n)).range}
variable {x : ℝ → exchangeSector N D fermionic}
variable (d : SpectralLimitData b E hf Vee ρ ρ' ρ'' T τ B x₀ L ψ x)

include he hD hv data d hτ in
/-- An L²-in-time H² potential gives graph-integrable forcing along the compact limit. -/
theorem SpectralLimitData.forcing_of_H2
    (hW : let Φ := fun t => ((x t).val : Wf N D)
          let W := nlsPot (fun t => nxV Vee ρ ρ'' t (Φ t)) ρ' Φ
          (∀ᵐ t ∂volume.restrict (Icc 0 τ), MemHs 2 (W t)) ∧
            IntervalIntegrable (fun t => normHsSq 2 (W t)) volume 0 τ) :
    let Φ := fun t => ((x t).val : Wf N D)
    let W := nlsPot (fun t => nxV Vee ρ ρ'' t (Φ t)) ρ' Φ
    let F := fun t => sectorPotentialAction (W t) (x t)
    ContinuousOn F (Icc 0 τ) ∧ ∃ H : ℝ → S, IntervalIntegrable H volume 0 τ ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 τ), MemHsN 2 (F t).val ∧
        hamAct Vee 0 (F t).val = (H t).val := by
  let Φ := fun t => ((x t).val : Wf N D)
  let W := nlsPot (fun t => nxV Vee ρ ρ'' t (Φ t)) ρ' Φ
  let F := fun t => sectorPotentialAction (W t) (x t)
  have hp := d.potential he hD hv hτ data
  obtain ⟨_, hw⟩ := hp.bounded
  have hwm t (ht : t ∈ Icc 0 τ) : MemL2 (W t) := (hw t ht).1.memL2
  have hc : ContinuousOn F (Icc 0 τ) := by
    intro t ht
    apply spectral_potAct_tendsto (B := B) hD W x (W t) (x t) (hwm t ht)
      (d.limit_h2 t ht).1 (nx_H11_le_H12 (d.limit_h12 t ht).1).1
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact ⟨hwm s hs, (d.limit_h2 s hs).1, (nx_H11_le_H12 (d.limit_h12 s hs).1).1,
        (d.limit_h2 s hs).2⟩
    · exact hp.continuous t ht
    · exact d.continuous_h11 t ht
  obtain ⟨C, hC, hb⟩ := spectral_potAct_h2 (N := N) hD
  let M (t : ℝ) := 1 + (C * B) * normHsSq 2 (W t)
  have hm : IntervalIntegrable M volume 0 τ := intervalIntegrable_const.add
    (hW.2.const_mul (C * B))
  refine ⟨hc, spectral_forcing_graph_integrable b E he hv hτ.1.le F hc M hm ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, hW.1] with t ht htW
  have heq : ⇑(F t).val = potAct (W t) (Φ t) :=
    sectorPotentialAction_apply hD _ _ (hwm t ht) (d.limit_h2 t ht).1
  rw [heq]
  obtain ⟨hm', hh⟩ := hb _ _ htW (d.limit_h2 t ht).1
  refine ⟨hm', ?_⟩
  have hbd := hh.trans (mul_le_mul_of_nonneg_left (d.limit_h2 t ht).2
    (mul_nonneg hC (nx_normHsSq_nonneg 2 _)))
  have hu := Real.sq_sqrt (ne_normHsSqN_nonneg 2 (potAct (W t) (Φ t)))
  dsimp only [M]
  nlinarith [sq_nonneg (√(normHsSqN 2 (potAct (W t) (Φ t))) - 1)]

include he hD hv data d hτ in
/-- The physical limiting forcing has continuous L² values and an integrable graph image. -/
theorem SpectralLimitData.forcing :
    let Φ := fun t => ((x t).val : Wf N D)
    let W := nlsPot (fun t => nxV Vee ρ ρ'' t (Φ t)) ρ' Φ
    let F := fun t => sectorPotentialAction (W t) (x t)
    ContinuousOn F (Icc 0 τ) ∧ ∃ H : ℝ → S, IntervalIntegrable H volume 0 τ ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 τ), MemHsN 2 (F t).val ∧
        hamAct Vee 0 (F t).val = (H t).val := by
  have hp := d.potential he hD hv hτ data
  exact d.forcing_of_H2 he hD hv hτ data ⟨hp.ae_h2, hp.integrable⟩

private theorem retarded_integral_limit {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {U : ℝ → X ≃ₗᵢ[ℂ] X} (hc : Continuous (fun p : ℝ × X => U p.1 p.2))
    {τ t : ℝ} (ht : t ∈ Icc 0 τ) (A : ℕ → ℝ → X) (F : ℝ → X)
    (ha : ∀ n, ContinuousOn (A n) (Icc 0 τ)) {B : ℝ}
    (hb : ∀ n, ∀ s ∈ Icc 0 τ, ‖A n s‖ ≤ B)
    (hf : ∀ s ∈ Icc 0 τ, Tendsto (fun n => A n s) atTop (𝓝 (F s))) :
    Tendsto (fun n => ∫ s in (0 : ℝ)..t, U (t-s) (A n s)) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, U (t-s) (F s))) := by
  have hs : Ioc 0 t ⊆ Icc 0 τ := fun s hs => ⟨hs.1.le, hs.2.trans ht.2⟩
  simp only [intervalIntegral.integral_of_le ht.1]
  apply tendsto_integral_filter_of_norm_le_const (μ := volume.restrict (Ioc 0 t))
  · refine Eventually.of_forall fun n => ?_
    have hp : ContinuousOn (fun s => (t-s, A n s)) (Icc 0 τ) :=
      (continuousOn_const.sub continuousOn_id).prodMk (ha n)
    exact ((hc.comp_continuousOn hp).mono hs).aestronglyMeasurable measurableSet_Ioc
  · refine ⟨B, Eventually.of_forall fun n => ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hst
    exact ((U (t-s)).norm_map _).le.trans (hb n s (hs hst))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hst
    exact ((U (t-s)).continuous.tendsto _).comp (hf s (hs hst))

set_option maxHeartbeats 900000 in -- Combine sector-valued integral and projection limits.
include he hD hv data d hτ in
/-- Equation (3.12) follows by passing the cofinal spectral solutions through the integral. -/
theorem SpectralLimitData.mild :
    let Φ := fun t => ((x t).val : Wf N D)
    let W := nlsPot (fun t => nxV Vee ρ ρ'' t (Φ t)) ρ' Φ
    ∀ t ∈ Icc 0 τ, x t = b.spectralEvolution E t x₀ -
      I • ∫ s in (0 : ℝ)..t, b.spectralEvolution E (t - s) (sectorPotentialAction (W s) (x s)) := by
  let Φ := fun t => ((x t).val : Wf N D)
  let W := nlsPot (fun t => nxV Vee ρ ρ'' t (Φ t)) ρ' Φ
  let F := fun t => sectorPotentialAction (W t) (x t)
  let A (n : ℕ) (t : ℝ) := nxU Vee ρ ρ' ρ'' T t (ψ n t).val.val
  let Z (n : ℕ) (t : ℝ) := sectorPotentialAction (A n t) (ψ n t).val
  let P (n : ℕ) := b.energyProjection E hf (L n)
  obtain ⟨_, hbound, hproj⟩ := d.projected_forcing he hD hv hτ data
  have hfinite := spectral_approximate_duhamel b E hf he hD hv data hτ d
  change ∀ t ∈ Icc 0 τ, x t = b.spectralEvolution E t x₀ -
    I • ∫ s in (0 : ℝ)..t, b.spectralEvolution E (t - s) (F s)
  intro t ht
  have hcP (n : ℕ) : ContinuousOn (fun s => P n (Z n s)) (Icc 0 τ) := (hfinite n).1
  have hint := retarded_integral_limit (b.continuous_spectralEvolution E) ht
    (fun n s => P n (Z n s)) F hcP hbound hproj
  have h0 := d.strong 0 ⟨le_rfl, hτ.1.le⟩
  rw [d.initial_limit] at h0
  let J (n : ℕ) := ∫ s in (0 : ℝ)..t, b.spectralEvolution E (t - s) (P n (Z n s))
  let Jlim := ∫ s in (0 : ℝ)..t, b.spectralEvolution E (t - s) (F s)
  have hfree : Tendsto (fun n => b.spectralEvolution E t (ψ n 0).val) atTop
      (𝓝 (b.spectralEvolution E t x₀)) := ((b.spectralEvolution E t).continuous.tendsto x₀).comp h0
  have hterm : Tendsto (fun n => I • J n) atTop (𝓝 (I • Jlim)) :=
    (show Tendsto J atTop (𝓝 Jlim) from hint).const_smul I
  have hsame : (fun n => b.spectralEvolution E t (ψ n 0).val - I • J n) =
      (fun n => (ψ n t).val) := funext fun n => ((hfinite n).2 t ht).symm
  have hlim : Tendsto (fun n => b.spectralEvolution E t (ψ n 0).val - I • J n) atTop
      (𝓝 (b.spectralEvolution E t x₀ - I • Jlim)) := hfree.sub hterm
  rw [hsame] at hlim
  exact tendsto_nhds_unique (d.strong t ht) hlim

end DFT.Continuum.Torus.TimeDependent.Density
