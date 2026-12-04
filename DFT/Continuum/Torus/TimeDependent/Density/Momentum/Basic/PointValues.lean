/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Basic.Defs
import ForMathlib.Analysis.Fourier.TorusPosition

/-!
# Point values: the positivity and reality hypotheses are statements about functions

`pointValue f x = ∑_k f̂(k) e^{ikx}` (used in the positivity hypothesis of Theorem 2.6) is the value
at `x` of the continuous representative of `fnToL2 f`, whenever the coefficients are summable — in
particular for `f ∈ H²` when `D ≤ 3`. Hence `ρ(t,x) ≥ c` for all `x` is the same as `ρ(t) ≥ c`
almost everywhere on `Λ`, and the reality condition `f̂(-k) = conj f̂(k)` says that `f` is real
almost everywhere.

## Main results

* `DensityData.positivity_ae`, `DensityData.real_ae`: the hypotheses of Theorem 2.6 on `ρ(t)` as
  statements about the density function.

The facts on point values used here (`summable_of_memHs_two`, `pointValue_eq_contOfCoeff`,
`forall_le_pointValue_iff_ae`, `isReal_iff_ae`) are in
`ForMathlib/Analysis/Fourier/TorusPosition.lean`.

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open MeasureTheory UnitAddTorus ForMathlib Set

variable {D : ℕ}

variable {N : ℕ} [NeZero N]

/-- Under the hypotheses of Theorem 2.6 (`D ≤ 3`), `ρ(t) ≥ c` almost everywhere on `Λ`. -/
theorem DensityData.positivity_ae (hD : D ≤ 3) {fermionic : Bool} {Ψ₀ : Wf N D}
    {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ} (h : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) :
    ∀ t (ht : t ∈ Icc 0 T), ∀ᵐ y ∂torusMeasure (Fin D),
      c ≤ (fnToL2 (ρ t) (h.mem_D.1.1 t ht).memL2 y).re := by
  intro t ht
  have h4 := h.mem_D.1.1 t ht
  have hs := summable_of_memHs_two hD (memHs_two_of_memHs_four h4)
  exact (forall_le_pointValue_iff_ae (ρ t) hs h4.memL2 c).1 (h.positivity t ht)

/-- Under the hypotheses of Theorem 2.6, `ρ(t)` is real almost everywhere. -/
theorem DensityData.real_ae {fermionic : Bool} {Ψ₀ : Wf N D}
    {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ} (h : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) :
    ∀ t (ht : t ∈ Icc 0 T), ∀ᵐ y ∂torusMeasure (Fin D),
      (fnToL2 (ρ t) (h.mem_D.1.1 t ht).memL2 y).im = 0 := by
  intro t ht
  exact (isReal_iff_ae _ _).1 (h.real t ht)

end DFT.Continuum.Torus.TimeDependent.Density
