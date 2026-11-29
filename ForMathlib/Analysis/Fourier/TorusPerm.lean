/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import ForMathlib.Analysis.Fourier.TorusCoeff

/-!
# Permuting the coordinates of the torus

For a permutation `e` of the coordinate set `d`, the map `t ↦ t ∘ e` of the torus `(ℝ/ℤ)^d`
preserves the normalized Haar measure, and composing with it permutes the Fourier coefficients:
the coefficients of `t ↦ f (t ∘ e)` are `n ↦ f̂ (n ∘ e)`.

## Main results

* `ForMathlib.measurePreserving_comp_equiv`
* `ForMathlib.mFourierCoeff_comp_equiv`
* `ForMathlib.compMeasurePreserving_ofCoeff`: the same on `L²`.
-/

namespace ForMathlib

open MeasureTheory UnitAddTorus

variable {d : Type*} [Fintype d]

/-- `t ↦ t ∘ e` as a measurable equivalence of the torus. -/
def compEquivMeas (e : d ≃ d) : UnitAddTorus d ≃ᵐ UnitAddTorus d :=
  MeasurableEquiv.arrowCongr' e.symm (MeasurableEquiv.refl _)

omit [Fintype d] in
theorem coe_compEquivMeas (e : d ≃ d) : ⇑(compEquivMeas e) = fun t => t ∘ e := by
  funext t i
  simp [compEquivMeas, MeasurableEquiv.arrowCongr', Equiv.arrowCongr']

theorem measurePreserving_compEquivMeas (e : d ≃ d) :
    MeasurePreserving (compEquivMeas e) (torusMeasure d) (torusMeasure d) :=
  measurePreserving_arrowCongr' (fun _ => AddCircle.haarAddCircle)
    (fun _ => AddCircle.haarAddCircle) e.symm (MeasurableEquiv.refl _)
    (fun _ => MeasurePreserving.id _)

/-- `t ↦ t ∘ e` preserves the normalized Haar measure of the torus. -/
theorem measurePreserving_comp_equiv (e : d ≃ d) :
    MeasurePreserving (fun t : UnitAddTorus d => t ∘ e) (torusMeasure d) (torusMeasure d) := by
  rw [← coe_compEquivMeas]
  exact measurePreserving_compEquivMeas e

theorem mFourier_comp_equiv (e : d ≃ d) (n : d → ℤ) (t : UnitAddTorus d) :
    mFourier (n ∘ e) (t ∘ e) = mFourier n t := by
  simp only [mFourier, ContinuousMap.coe_mk, Function.comp_apply]
  exact Equiv.prod_comp e fun i => fourier (n i) (t i)

/-- The Fourier coefficients of `t ↦ f (t ∘ e)` are `n ↦ f̂ (n ∘ e)`. -/
theorem mFourierCoeff_comp_equiv (e : d ≃ d) (f : UnitAddTorus d → ℂ) (n : d → ℤ) :
    mFourierCoeff (fun t => f (t ∘ e)) n = mFourierCoeff f (n ∘ e) := by
  have hint := (measurePreserving_compEquivMeas e).integral_comp'
    (fun s => mFourier (-(n ∘ e)) s • f s)
  rw [coe_compEquivMeas] at hint
  have hfun : (fun t : UnitAddTorus d => mFourier (-n) t • f (t ∘ e)) =
      fun t => mFourier (-(n ∘ e)) (t ∘ e) • f (t ∘ e) := by
    funext t
    rw [show -(n ∘ e) = (-n) ∘ e from rfl, mFourier_comp_equiv]
  unfold mFourierCoeff
  rw [hfun]
  exact hint

omit [Fintype d] in
/-- Reindexing square-summable coefficients by a permutation keeps them square summable. -/
theorem summable_sq_comp_equiv (e : d ≃ d) {c : (d → ℤ) → ℂ} (hc : Summable fun n => ‖c n‖ ^ 2) :
    Summable fun n : d → ℤ => ‖c (n ∘ e)‖ ^ 2 :=
  (Equiv.summable_iff (e.arrowCongr (Equiv.refl ℤ)).symm).mpr hc

/-- On `L²`, composing with `t ↦ t ∘ e` permutes the coefficients. -/
theorem compMeasurePreserving_ofCoeff (e : d ≃ d) (c : (d → ℤ) → ℂ)
    (hc : Summable fun n => ‖c n‖ ^ 2) :
    Lp.compMeasurePreserving (fun t : UnitAddTorus d => t ∘ e) (measurePreserving_comp_equiv e)
        (ofCoeff c hc) = ofCoeff (fun n => c (n ∘ e)) (summable_sq_comp_equiv e hc) := by
  apply eq_of_mFourierCoeff_eq
  intro n
  rw [mFourierCoeff_ofCoeff, mFourierCoeff_congr_ae
    (Lp.coeFn_compMeasurePreserving _ (measurePreserving_comp_equiv e)) n]
  exact (mFourierCoeff_comp_equiv e _ n).trans (mFourierCoeff_ofCoeff c hc _)

end ForMathlib
