/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import ForMathlib.Analysis.Fourier.TorusCoeff
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Reflection `y ↦ -y` on the torus, and finitely supported coefficients

Small generic facts used to translate between functions on the torus `(ℝ/ℤ)^d` and their Fourier
coefficients: the plane waves under the reflection `y ↦ -y`, the invariance of the Haar measure
`torusMeasure d` under it, and summability of finitely supported coefficient families
(trigonometric polynomials).

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

namespace ForMathlib

open MeasureTheory UnitAddTorus

variable {d : Type*} [Fintype d]

/-- A finitely supported family of complex numbers is summable. -/
theorem summable_of_finite_support {ι : Type*} {c : ι → ℂ} (hc : (Function.support c).Finite) :
    Summable c := by
  classical
  exact summable_of_ne_finset_zero (s := hc.toFinset) fun m hm => by simpa using hm

/-- `e^{-2πi(-n)·(-y)} = e^{2πi n·y}`. -/
theorem mFourier_neg_neg (n : d → ℤ) (y : UnitAddTorus d) :
    mFourier (-n) (-y) = mFourier n y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.neg_apply, fourier_apply, neg_zsmul, zsmul_neg,
    neg_neg]

/-- The Haar measure of the torus is invariant under `y ↦ -y`. -/
instance isNegInvariant_torusMeasure : (torusMeasure d).IsNegInvariant := by
  have : (AddCircle.haarAddCircle (T := 1)).IsNegInvariant :=
    Measure.IsAddHaarMeasure.isNegInvariant_of_regular _
  exact Measure.pi.isNegInvariant _

/-- The Haar measure of the torus is an additive Haar measure. -/
instance isAddHaarMeasure_torusMeasure : (torusMeasure d).IsAddHaarMeasure := by
  unfold torusMeasure
  infer_instance

/-- Plane waves are additive characters: `e^{2πi n·(a + b)} = e^{2πi n·a} e^{2πi n·b}`. -/
theorem mFourier_add_apply (n : d → ℤ) (a b : UnitAddTorus d) :
    mFourier n (a + b) = mFourier n a * mFourier n b := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, smul_add,
    AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

end ForMathlib
