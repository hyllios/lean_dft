/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Spectral.Dynamics
import ForMathlib.Analysis.ODE.UnitaryDuhamel

/-!
# Duhamel formula for the interacting torus Hamiltonian

## Main results

* `spectral_duhamel_iff` gives the mild and differential formulations on the true H²
  operator domain. The statement is (statement pending approval).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Set MeasureTheory

variable {N D : ℕ} [NeZero N] {fermionic : Bool} {Vee : Fn D}
variable {ι : Type} (b : HilbertBasis ι ℂ (exchangeSector N D fermionic)) (E : ι → ℝ)
variable (he : ∀ i, MemHsN 2 (b i).val ∧ hamAct Vee 0 (b i).val = (E i : ℂ) • (b i).val)

local notation3 "S" => ↥(exchangeSector N D fermionic)

include he in
/-- For a continuous L² forcing and a curve in the operator domain, the unshifted spectral
Duhamel formula is equivalent to the initial condition and Schrödinger equation on [0,T]. -/
theorem spectral_duhamel_iff (hv : VeeAssumption Vee) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : S) (ψ H F : ℝ → S) (hF : ContinuousOn F (Icc 0 T))
    (hH : ∀ t ∈ Icc 0 T, MemHsN 2 (ψ t).val ∧ hamAct Vee 0 (ψ t).val = (H t).val) :
    (ψ 0 = x₀ ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (-I • (H t + F t)) (Icc 0 T) t) ↔
      ∀ t ∈ Icc 0 T, ψ t = b.spectralEvolution E t x₀ -
        I • ∫ s in (0 : ℝ)..t, b.spectralEvolution E (t-s) (F s) := by
  exact ForMathlib.unitary_duhamel_iff (b.spectralEvolution E) (b.spectralEvolution_zero E)
    (b.spectralEvolution_add E) (b.continuous_spectralEvolution E) hT x₀ ψ H F hF
    (fun t ht r => spectralEvolution_hasDerivAt b E he hv r _ _ (hH t ht).1 (hH t ht).2)

end DFT.Continuum.Torus.TimeDependent.Density
