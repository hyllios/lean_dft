/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import ForMathlib.MeasureTheory.Integral.IntervalIntegral.PrimitiveParts
import DFT.Continuum.Torus.TimeDependent.Density.SpectralLimit.WeakTest
import DFT.Continuum.Torus.TimeDependent.Density.SpectralLimit.ProjectedForcing
import DFT.Continuum.Torus.TimeDependent.Density.SpectralLimit.UniformForcing
import DFT.Continuum.Torus.TimeDependent.Density.SpectralLimit.ApproximateEquation

/-!
# Testing the spectral approximants and removing the cutoff

## Main results

`spectral_weak_equation_of_projected` passes to the weak equation from any family of projected
finite equations whose forcings are bounded and converge pointwise; it is shared with
`spectral_indexed_weak_equation`.
`SpectralLimitData.weak_equation` passes to the limit in the regularized differential
equations of Lemma 3.9. Hamiltonian symmetry moves the unbounded operator to the
test curve before the limit. The endpoint traces and the force then converge
in the sector norm. Statement pending approval.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Set Filter MeasureTheory Topology
open scoped lp

variable {N D : ℕ} [NeZero N] {fermionic : Bool} {Vee : Fn D}
variable {ι : Type} {b : HilbertBasis ι ℂ (exchangeSector N D fermionic)} {E : ι → ℝ}
variable {hf : ∀ L : ℝ, {i | E i ≤ L}.Finite}
local notation3 "S" => ↥(exchangeSector N D fermionic)

omit [NeZero N] in
private theorem sector_pair (z w : S) : inner ℂ z w = innerN z.val w.val := by
  change inner ℂ z.val w.val = _
  simp only [lp.inner_eq_tsum, RCLike.inner_apply', innerN]

set_option maxHeartbeats 850000 in -- Coordinate integral limits with dependent spectral ranges.
/-- Passage to the weak equation from the projected finite equations: if the projected forcings
are uniformly bounded and converge pointwise to `F`, the strong limit `x` solves the weak
equation with forcing `F`. -/
theorem spectral_weak_equation_of_projected
    (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)
    (hv : VeeAssumption Vee) {T τ : ℝ} (hτ : τ ∈ Ioc 0 T) {x₀ : S}
    {L : ℕ → ℝ} {ψ : (n : ℕ) → ℝ → (b.energyProjection E hf (L n)).range} {x : ℝ → S}
    (hL : Tendsto L atTop atTop) (hunit : ∀ n, ∀ t ∈ Icc 0 T, ‖ψ n t‖ = 1)
    (h2 : ∀ n, ∀ t ∈ Icc 0 τ, MemHsN 2 (ψ n t).val.val) (hx0 : x 0 = x₀)
    (hx : ∀ t ∈ Icc 0 τ, Tendsto (fun n => (ψ n t).val) atTop (𝓝 (x t)))
    (q : ℕ → ℝ → S) (F : ℝ → S) (M : ℝ)
    (hpbound : ∀ n, ∀ t ∈ Icc 0 τ, ‖b.energyProjection E hf (L n) (q n t)‖ ≤ M)
    (hpconv : ∀ t ∈ Icc 0 τ,
      Tendsto (fun n => b.energyProjection E hf (L n) (q n t)) atTop (𝓝 (F t)))
    (hode : ∀ n,
      let P := b.energyProjection E hf (L n)
      let H := fun t => (spectralGraphOperator b E hf (L n) he hv 0 (ψ n t)).val
      ContinuousOn (fun t => P (q n t)) (Icc 0 τ) ∧ ContinuousOn H (Icc 0 τ) ∧
        (∀ t, hamAct Vee 0 (ψ n t).val.val = ⇑(H t).val) ∧
        ∀ t ∈ Icc 0 τ, HasDerivWithinAt (fun s => (ψ n s).val)
          (-I • (H t + P (q n t))) (Icc 0 τ) t) :
    SpectralWeakEquation Vee τ x₀ x F := by
  let z (n : ℕ) (s : ℝ) : S := (ψ n s).val
  let p (n : ℕ) (s : ℝ) : S := b.energyProjection E hf (L n) (q n s)
  let H (n : ℕ) (s : ℝ) := (spectralGraphOperator b E hf (L n) he hv 0 (ψ n s)).val
  intro t ht y v A test
  have hsub : Icc 0 t ⊆ Icc 0 τ := Icc_subset_Icc le_rfl ht.2
  have hs (s : ℝ) (h : s ∈ Ioc 0 t) : s ∈ Icc 0 τ := hsub ⟨h.1.le, h.2⟩
  let P (n : ℕ) := b.energyProjection E hf (L n)
  have pn (n : ℕ) (z : S) : ‖P n z‖ ≤ ‖z‖ := by
    let := b.finiteDimensional_energySubspace E (L n) (hf _)
    exact (b.energySubspace E (L n)).norm_starProjection_apply_le z
  let G (s : ℝ) (a f w : S) := inner ℂ (v s) a - I * (inner ℂ (A s) a + inner ℂ w f)
  have hfin n : inner ℂ (y t) (z n t) - inner ℂ (y 0) (z n 0) =
      ∫ s in (0 : ℝ)..t, G s (z n s) (p n s) (P n (y s)) := by
    obtain ⟨hp, hH, hid, hd⟩ := hode n
    let g (s : ℝ) := -I • (H n s + p n s)
    have hc : ContinuousOn g (Icc 0 t) := ((hH.add hp).const_smul (-I)).mono hsub
    have hh := ForMathlib.intervalIntegral_inner_primitive_parts ht.1 y v (z n) g
      test.velocity_integrable test.primitive hc
      (fun r hr => (hd r (hsub hr)).mono hsub)
    rw [hh, intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    apply integral_congr_ae
    filter_upwards [test.graph, ae_restrict_mem measurableSet_Ioc] with s hys hst
    have hsym : inner ℂ (y s) (H n s) = inner ℂ (A s) (z n s) := by
      rw [sector_pair, sector_pair, ← hid s, ← hys.2]
      exact ne_ham0_sym hv hys.1 (h2 n s (hs s hst))
    have hproj := ((spectralCutoff_projection b E hf).1 (L n)).1
    have hfix : P n (p n s) = p n s := LinearMap.congr_fun hproj.isIdempotentElem _
    have heq : inner ℂ (P n (y s)) (p n s) = inner ℂ (y s) (p n s) := by
      exact (hproj.isSymmetric (y s) (p n s)).trans (congrArg (inner ℂ (y s)) hfix)
    simp only [g, G, inner_smul_right, inner_add_right, hsym, heq]
    ring
  have hcZ n : ContinuousOn (z n) (Icc 0 τ) :=
    fun s h => ((hode n).2.2.2 s h).continuousWithinAt
  have hcP n : ContinuousOn (p n) (Icc 0 τ) := (hode n).1
  let μ := volume.restrict (Ioc 0 t)
  have hvI : Integrable v μ := test.velocity_integrable.1
  have haI : Integrable A μ := test.image_integrable.1
  have hyI : Integrable y μ := test.value_integrable.1
  have hlim : Tendsto (fun n => ∫ s in (0 : ℝ)..t, G s (z n s) (p n s) (P n (y s))) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, G s (x s) (F s) (y s))) := by
    simp only [intervalIntegral.integral_of_le ht.1]
    apply tendsto_integral_of_dominated_convergence (fun s => ‖v s‖ + (‖A s‖ + ‖y s‖ * M))
    · intro n
      have hI : Ioc 0 t ⊆ Icc 0 τ := fun _ h => hs _ h
      have hz := ((hcZ n).mono hI).aestronglyMeasurable (μ := volume) measurableSet_Ioc
      have hpf := ((hcP n).mono hI).aestronglyMeasurable (μ := volume) measurableSet_Ioc
      have hpY := (P n).continuous.comp_aestronglyMeasurable hyI.aestronglyMeasurable
      exact (hvI.aestronglyMeasurable.inner hz).sub (aestronglyMeasurable_const.mul
        ((haI.aestronglyMeasurable.inner hz).add (hpY.inner hpf)))
    · exact hvI.norm.add (haI.norm.add (hyI.norm.mul_const M))
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hst
      have hu : ‖z n s‖ = 1 := hunit n s ⟨(hs s hst).1, (hs s hst).2.trans hτ.2⟩
      have h₁ (w : S) : ‖inner ℂ w (z n s)‖ ≤ ‖w‖ := by
        simpa only [hu, mul_one] using norm_inner_le_norm w (z n s) (𝕜 := ℂ)
      have h₂ := (norm_inner_le_norm (𝕜 := ℂ) (P n (y s)) (p n s)).trans
        (mul_le_mul (pn n _) (hpbound n s (hs s hst)) (norm_nonneg _) (norm_nonneg _))
      apply (norm_sub_le ..).trans
      rw [norm_mul, Complex.norm_I, one_mul]
      exact add_le_add (h₁ _) ((norm_add_le ..).trans (add_le_add (h₁ _) h₂))
    · filter_upwards [ae_restrict_mem measurableSet_Ioc,
        test.cutoff_converges b E hf he hv hL] with s hst hproj
      have hz : Tendsto (fun n => z n s) atTop (𝓝 (x s)) := hx s (hs s hst)
      exact (tendsto_const_nhds.inner hz).sub (tendsto_const_nhds.mul
        ((tendsto_const_nhds.inner hz).add (hproj.2.inner (hpconv s (hs s hst)))))
  have h0 := hx 0 ⟨le_rfl, hτ.1.le⟩
  rw [hx0] at h0
  have hleft := (tendsto_const_nhds (x := y t) |>.inner (hx t ht) (𝕜 := ℂ)).sub
    (tendsto_const_nhds (x := y 0) |>.inner h0 (𝕜 := ℂ))
  exact tendsto_nhds_unique hleft (hlim.congr fun n => (hfin n).symm)

/-- Limit of the finite equations against absolutely continuous test curves in the graph domain. -/
theorem SpectralLimitData.weak_equation
    (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)
    (hD : D ≤ 3) (hv : VeeAssumption Vee) {ρ ρ' ρ'' : ℝ → Fn D} {T τ B c : ℝ}
    (hτ : τ ∈ Ioc 0 T) {x₀ : S} (data : DensityData N fermionic x₀.val ρ ρ' ρ'' T c)
    {L : ℕ → ℝ} {ψ : (n : ℕ) → ℝ → (b.energyProjection E hf (L n)).range} {x : ℝ → S}
    (d : SpectralLimitData b E hf Vee ρ ρ' ρ'' T τ B x₀ L ψ x) :
    let Φ := fun t => ((x t).val : Wf N D)
    let W := nlsPot (fun t => nxV Vee ρ ρ'' t (Φ t)) ρ' Φ
    SpectralWeakEquation Vee τ x₀ x (fun t => sectorPotentialAction (W t) (x t)) := by
  let W := nlsPot (fun t => nxV Vee ρ ρ'' t (x t).val) ρ' fun t => (x t).val
  let F (s : ℝ) := sectorPotentialAction (W s) (x s)
  let q (n : ℕ) (s : ℝ) : S :=
    sectorPotentialAction (nxU Vee ρ ρ' ρ'' T s (ψ n s).val.val) (ψ n s).val
  obtain ⟨M, hpbound, _⟩ := d.projected_forcing he hD hv hτ data
  have uniform := d.uniform_forcing he hD hv hτ data
  have hpconv (s : ℝ) (hs : s ∈ Icc 0 τ) :
      Tendsto (fun n => b.energyProjection E hf (L n) (q n s)) atTop (𝓝 (F s)) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [uniform ε hε] with n hn
    simpa only [dist_eq_norm] using (show ‖_ - F s‖ < ε from (hn s hs).2)
  exact spectral_weak_equation_of_projected he hv hτ d.cofinal d.unit
    (fun n t ht => (d.approx_h2 n t ht).1) d.initial_limit d.strong q F M hpbound hpconv
    (spectral_approximate_ode b E hf he hD hv data hτ d)

end DFT.Continuum.Torus.TimeDependent.Density
