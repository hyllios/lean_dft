/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import Mathlib.Analysis.Distribution.Sobolev

/-!
# First-order Sobolev membership from the distributional derivatives

## Main results

* `TemperedDistribution.memSobolev_one_of_lineDeriv` recovers the Fourier H¹ condition
  from L² control of a distribution and its first derivatives in an orthonormal basis.
-/

open MeasureTheory FourierTransform
open scoped SchwartzMap LineDeriv Laplacian

namespace TemperedDistribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma bessel_two_eq (f : 𝓢'(E, ℂ)) :
    besselPotential E ℂ 2 f = f - (((2 * Real.pi : ℂ)^2)⁻¹) • (Δ f) := by
  let g : E → ℂ := fun x => (‖x‖^2 : ℝ)
  have hg : g.HasTemperateGrowth := by dsimp [g]; fun_prop
  have h1 : (fun _ : E => (1 : ℂ)).HasTemperateGrowth := by fun_prop
  have hadd : fourierMultiplierCLM ℂ ((fun _ : E => (1 : ℂ)) + g) f =
      f + fourierMultiplierCLM ℂ g f := by
    simp only [fourierMultiplierCLM_apply, smulLeftCLM_add h1 hg,
      add_apply, smulLeftCLM_const, one_smul, fourierInv_add, fourierInv_fourier_eq]
  rw [besselPotential, laplacian_eq_fourierMultiplierCLM]
  have symb : (fun x : E => Complex.ofReal ((1 + ‖x‖^2) ^ ((2:ℝ)/2))) =
      (fun _ => (1 : ℂ)) + g := by
    funext x; norm_num [g]
  rw [symb,hadd]
  change f + fourierMultiplierCLM ℂ g f = f - _ • _ • fourierMultiplierCLM ℂ g f
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  push_cast
  simp [Real.pi_ne_zero]

/-- If a square-integrable distribution has square-integrable weak derivatives in each
direction of an orthonormal basis, it belongs to the Fourier Sobolev space H¹. -/
theorem memSobolev_one_of_lineDeriv {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {f : 𝓢'(E, ℂ)} (hf : MemSobolev 0 2 f)
    (hd : ∀ i, MemSobolev 0 2 (∂_{b i} f)) : MemSobolev 1 2 f := by
  have hsum (s : Finset ι) : MemSobolev (-1) 2 (∑ i ∈ s, ∂_{b i} (∂_{b i} f)) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (show MemSobolev (-1) 2 (∂_{b i} (∂_{b i} f)) by
        simpa using (hd i).lineDerivOp (m := b i)).add ih
  have hΔ : MemSobolev (-1) 2 (Δ f) := by rw [laplacian_eq_sum b]; exact hsum _
  have h := (hf.mono (by norm_num : (-1:ℝ) ≤ 0)).sub
    (hΔ.smul (((2 * Real.pi : ℂ)^2)⁻¹))
  rw [← bessel_two_eq, memSobolev_besselPotential_iff] at h
  norm_num at h
  exact h

end TemperedDistribution
