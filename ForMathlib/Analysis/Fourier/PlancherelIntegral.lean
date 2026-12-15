/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# The Fourier integral of an integrable vector in L²

## Main results

* `MeasureTheory.Lp.fourier_ae_eq_integral` identifies the Plancherel transform
  of an integrable function almost everywhere.
-/

namespace MeasureTheory.Lp
open FourierTransform SchwartzMap Real
open scoped ContDiff

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem fourier_ae_eq_integral (u : Lp H 2 (volume : Measure E)) (hu : Integrable (⇑u)) :
    ⇑(𝓕 u : Lp H 2 (volume : Measure E)) =ᵐ[volume] 𝓕 (⇑u) := by
  have hc : Continuous (𝓕 (⇑u)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hu
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕 u)).locallyIntegrable (by norm_num)) hc.locallyIntegrable ?_
  intro g hg hs
  let f : 𝓢(E, ℂ) := (hs.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg)
  have he : ∫ x, f x • (𝓕 u : Lp H 2 (volume : Measure E)) x = ∫ x, f x • 𝓕 (⇑u) x := by
    rw [← Lp.toTemperedDistribution_apply, ← Lp.fourier_toTemperedDistribution_eq,
      TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ E)
      Real.continuous_fourierChar continuous_inner f.integrable hu
  simp_rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact he

end MeasureTheory.Lp
