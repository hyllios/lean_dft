/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TDDFT.SpectralLimitPotential
import ForMathlib.Analysis.Fourier.TorusSobolevWeakLimit

/-!
# Weak extraction of the physical spectral potentials

## Main results

* `SpectralLimitData.weak_potential` extracts a subsequence of the actual Schrödinger
  potentials in Bochner L² of H², identifies its weak limit and retains the energy bound.
  (statement pending approval)
-/

namespace DFT.Continuum.Torus.TDDFT

open Set Filter Topology MeasureTheory
open scoped lp

variable {N D : ℕ} [NeZero N] {fermionic : Bool} {Vee : Fn D}
variable {ι : Type} {b : HilbertBasis ι ℂ (exchangeSector N D fermionic)} {E : ι → ℝ}
variable {hf : ∀ L : ℝ, {i | E i ≤ L}.Finite}
variable (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)
variable (hD : D ≤ 3) (hv : VeeAssumption Vee) {ρ ρ' ρ'' : ℝ → Fn D} {T τ B c : ℝ}
variable (hτ : τ ∈ Ioc 0 T) {x₀ : exchangeSector N D fermionic}
variable (data : DensityData N fermionic x₀.val ρ ρ' ρ'' T c)
variable {L : ℕ → ℝ} {ψ : (n : ℕ) → ℝ → (b.energyProjection E hf (L n)).range}
variable {x : ℝ → exchangeSector N D fermionic}
variable (d : SpectralLimitData b E hf Vee ρ ρ' ρ'' T τ B x₀ L ψ x)

omit [NeZero N] in
private theorem coeff_of_l2 {α : Type*} {l : Filter α} (f : α → Fn D) (g : Fn D)
    (hm : ∀ᶠ i in l, MemL2 (f i - g))
    (hc : Tendsto (fun i => normL2Sq (f i - g)) l (𝓝 0)) (q : Mom D) :
    Tendsto (fun i => f i q) l (𝓝 (g q)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h := hc.sqrt
  rw [Real.sqrt_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [hm] with i hi
  exact Real.le_sqrt_of_sq_le (hi.le_tsum q fun _ _ => sq_nonneg _)

include he hD hv data d hτ in
/-- The self-consistent potentials of the spectral approximants have a Bochner weak
subsequence on the common interval of the mixed Sobolev compactness theorem. -/
theorem SpectralLimitData.weak_potential :
    let μ := volume.restrict (Icc (0 : ℝ) τ)
    let Φ := fun t => ((x t).val : Wf N D)
    let W := nlsPot (fun t => nxV Vee ρ ρ'' t (Φ t)) ρ' Φ
    let A := fun n t => nxU Vee ρ ρ' ρ'' T t (ψ n t).val.val
    ∃ (u : ℕ → Lp (ℓ²(Mom D, ℂ)) 2 μ) (φ : ℕ → ℕ) (v : Lp (ℓ²(Mom D, ℂ)) 2 μ),
      StrictMono φ ∧
      (∀ n, ∀ᵐ t ∂μ, ∀ q, (u n t) q = (√(1 + kSq q ^ 2) : ℂ) * A n t q) ∧
      (∀ z, Tendsto (fun n => inner ℂ (u (φ n)) z) atTop (𝓝 (inner ℂ v z))) ∧
      (∀ᵐ t ∂μ, ∀ q, v t q = (√(1 + kSq q ^ 2) : ℂ) * W t q) ∧
      ‖v‖ ^ 2 ≤ B
  := by
  let Φ := fun t => ((x t).val : Wf N D)
  let W := nlsPot (fun t => nxV Vee ρ ρ'' t (Φ t)) ρ' Φ
  let U n (t : ℝ) (z : (b.energyProjection E hf (L n)).range) := nxU Vee ρ ρ' ρ'' T t z.val.val
  let A n (t : ℝ) := U n t (ψ n t)
  have hp := d.potential he hD hv hτ data
  have hsub : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc le_rfl hτ.2
  have h2 n t (z : (b.energyProjection E hf (L n)).range) : MemHs 2 (U n t z) :=
    (data.spectralPotential_props b E hf he hD hv (L n)).1 t z
  have hcont n q : ContinuousOn (fun t => A n t q) (Icc 0 τ) := by
    obtain ⟨_, _, hlip, _, htme⟩ := data.spectralPotential_props b E hf he hD hv (L n)
    obtain ⟨K, _, hk⟩ := hlip 1
    intro t ht
    have hct := ((d.ode n t (hsub ht)).mono hsub).continuousWithinAt
    have hdiff : Tendsto (fun s => ‖ψ n s - ψ n t‖ ^ 2) (𝓝[Icc 0 τ] t) (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hct).pow 2
    have hl := ((hdiff.const_mul (2*K)).add
      (((htme (ψ n t) t).mono_left nhdsWithin_le_nhds).const_mul 2))
    simp only [mul_zero, add_zero] at hl
    apply coeff_of_l2 (A n) (A n t) (Eventually.of_forall fun s =>
      qb_memL2_sub (h2 n s _).memL2 (h2 n t _).memL2) _ q
    refine squeeze_zero' (Eventually.of_forall fun _ => nx_normL2Sq_nonneg _) ?_ hl
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hb := hk s (ψ n s) (ψ n t) (d.unit n s (hsub hs)).le (d.unit n t (hsub ht)).le
    have hh := nx_normL2Sq_sub_le
      (qb_memL2_sub (h2 n s (ψ n s)).memL2 (h2 n s (ψ n t)).memL2)
      (qb_memL2_sub (h2 n s (ψ n t)).memL2 (h2 n t (ψ n t)).memL2)
    exact hh.trans (by dsimp [U] at *; linarith)
  obtain ⟨M, _, hM⟩ := hp.uniform
  apply spectral_potential_weak_subsequence hτ.1.le (A := A) (W := W)
    (fun n t _ => h2 n t _) hcont _ _ d.potential_integrable d.potential_bound
  · intro t ht q
    exact coeff_of_l2 _ _ (Eventually.of_forall fun n =>
      qb_memL2_sub (h2 n t _).memL2 (hp.bounded.choose_spec t ht).1.memL2) (hp.converge t ht) q
  · intro q
    refine ⟨√M, fun n t ht => Real.le_sqrt_of_sq_le ?_⟩
    exact ((h2 n t _).memL2.le_tsum q fun _ _ => sq_nonneg _).trans (hM n t ht)

end DFT.Continuum.Torus.TDDFT
