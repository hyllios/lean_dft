/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.SpectralLimit.UniformMultiplication

/-!
# Uniform convergence of the moving spectral projections of the physical force

Energy projections are contractions. Their pointwise strong convergence is
uniform on the compact image of the continuous limiting force.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set Filter MeasureTheory Topology

variable {N D : ℕ} [NeZero N] {fermionic : Bool} {Vee : Fn D}
variable {ι : Type} {b : HilbertBasis ι ℂ (exchangeSector N D fermionic)} {E : ι → ℝ}
variable {hf : ∀ L : ℝ, {i | E i ≤ L}.Finite}

local notation3 "S" => ↥(exchangeSector N D fermionic)

private theorem uniform_image {τ : ℝ} (F : ℝ → S) (hc : ContinuousOn F (Icc 0 τ))
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc 0 τ, ‖b.energyProjection E hf (L n) (F t)-F t‖ < ε := by
  let P (n : ℕ) := b.energyProjection E hf (L n)
  have hd (n : ℕ) (u v : S) : dist (P n u) (P n v) ≤ dist u v := by
    rw [dist_eq_norm,←map_sub,dist_eq_norm]
    let := b.finiteDimensional_energySubspace E (L n) (hf _)
    exact (b.energySubspace E (L n)).norm_starProjection_apply_le _
  have compact := isCompact_Icc.image_of_continuousOn hc
  intro ε hε
  have he : 0 < ε/4 := by positivity
  obtain ⟨s,hs,hcover⟩ := Metric.totallyBounded_iff.mp compact.totallyBounded (ε/4) he
  have hp : ∀ᶠ n in atTop, ∀ z ∈ s, dist (P n z) z < ε/4 :=
    (Filter.eventually_all_finite hs).2 (fun z _ =>
      Metric.tendsto_nhds.1 (((spectralCutoff_projection b E hf).2 z).comp hL) _ he)
  filter_upwards [hp] with n hn
  intro t ht
  obtain ⟨z,hz,hclose⟩ := Set.mem_iUnion₂.mp (hcover ⟨t,ht,rfl⟩)
  change dist (F t) z < ε/4 at hclose
  rw [← dist_eq_norm]
  change dist (P n (F t)) (F t) < ε
  have h := dist_triangle (P n (F t)) (P n z) (F t)
  have h' := dist_triangle (P n z) z (F t)
  rw [dist_comm z (F t)] at h'
  linarith [hn z hz,hd n (F t) z]

/-- Uniform in time convergence in many-body L² of the nonlinear product and
its energy-cutoff projection, for the actual cofinal spectral family. -/
theorem SpectralLimitData.uniform_forcing
    (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)
    (hD : D ≤ 3) (hv : VeeAssumption Vee) {ρ ρ' ρ'' : ℝ → Fn D} {T τ B c : ℝ}
    (hτ : τ ∈ Ioc 0 T) {x₀ : S} (data : DensityData N fermionic x₀.val ρ ρ' ρ'' T c)
    {L : ℕ → ℝ} {ψ : (n : ℕ) → ℝ → (b.energyProjection E hf (L n)).range} {x : ℝ → S}
    (d : SpectralLimitData b E hf Vee ρ ρ' ρ'' T τ B x₀ L ψ x) :
    let Φ := fun t => ((x t).val : Wf N D)
    let V := fun t => nxV Vee ρ ρ'' t (Φ t)
    let W := nlsPot V ρ' Φ
    let z := fun n t => ((ψ n t).val.val : Wf N D)
    let A := fun n t => nxU Vee ρ ρ' ρ'' T t (z n t)
    let F := fun t => sectorPotentialAction (W t) (x t)
    let Z := fun n t => sectorPotentialAction (A n t) (ψ n t).val
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc 0 τ, ‖Z n t - F t‖ < ε ∧
      ‖b.energyProjection E hf (L n) (Z n t) - F t‖ < ε := by
  let Φ (t : ℝ) : Wf N D := (x t).val
  let V (t : ℝ) := nxV Vee ρ ρ'' t (Φ t)
  let W := nlsPot V ρ' Φ
  let F (t : ℝ) := sectorPotentialAction (W t) (x t)
  let Z n t := sectorPotentialAction (nxU Vee ρ ρ' ρ'' T t (ψ n t).val.val) (ψ n t).val
  let P n := b.energyProjection E hf (L n)
  have hpot := d.potential he hD hv hτ data
  obtain ⟨_,hm⟩ := hpot.bounded
  have hc : ContinuousOn F (Icc 0 τ) := by
    intro t ht
    apply spectral_potAct_tendsto (B := B) hD W x (W t) (x t) ((hm t ht).1.memL2)
      (d.limit_h2 t ht).1 (nx_H11_le_H12 (d.limit_h12 t ht).1).1
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact ⟨(hm s hs).1.memL2,(d.limit_h2 s hs).1,
        (nx_H11_le_H12 (d.limit_h12 s hs).1).1,(d.limit_h2 s hs).2⟩
    · exact hpot.continuous t ht
    · exact d.continuous_h11 t ht
  have hup := d.uniform_product he hD hv hτ data
  dsimp only
  intro ε hε
  filter_upwards [hup (ε/2) (half_pos hε),
    uniform_image (b := b) (E := E) (hf := hf) F hc d.cofinal (ε/2) (half_pos hε)] with n hn hp
  intro t ht
  have h := hn t ht
  change ‖Z n t-F t‖ < ε/2 at h
  refine ⟨h.trans (half_lt_self hε),?_⟩
  change ‖P n (Z n t)-F t‖ < ε
  have contraction : ‖P n (Z n t)-P n (F t)‖ ≤ ‖Z n t-F t‖ := by
    rw [←map_sub]
    let := b.finiteDimensional_energySubspace E (L n) (hf _)
    exact (b.energySubspace E (L n)).norm_starProjection_apply_le _
  have tr := dist_triangle (P n (Z n t)) (P n (F t)) (F t)
  simp only [dist_eq_norm] at tr
  linarith [hp t ht]

end DFT.Continuum.Torus.TimeDependent.Density
