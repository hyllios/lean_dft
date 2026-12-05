/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Local logarithm of the determinant

## Main results

* `Matrix.hasDerivAt_localLogDet` gives the trace of the inverse times the variation.
  Dividing by the determinant at the centre puts the logarithm argument at one.
-/

@[expose] public section

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A trace logarithm normalized to vanish at the invertible centre `G`. -/
noncomputable def localLogDet (G A : Matrix ι ι ℂ) : ℂ := Complex.log (A.det / G.det)

private theorem hasDerivAt_det_one_add (M : Matrix ι ι ℂ) :
    HasDerivAt (fun t : ℂ => (1 + t • M).det) M.trace 0 := by
  let p := det (1 + (Polynomial.X : Polynomial ℂ) • M.map Polynomial.C)
  have he (t : ℂ) : p.eval t = (1 + t • M).det := by
    change Polynomial.evalRingHom t _ = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [map_apply, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    split <;> simp [mul_comm]
  simpa only [he, p, derivative_det_one_add_X_smul] using p.hasDerivAt 0

/-- Jacobi's trace formula in a local logarithm chart around any invertible complex matrix. -/
theorem hasDerivAt_localLogDet (G X : Matrix ι ι ℂ) (hG : IsUnit G.det) :
    HasDerivAt (fun t : ℂ => localLogDet G (G + t • X)) (G⁻¹ * X).trace 0 := by
  have factor (t : ℂ) : G + t • X = G * (1 + t • (G⁻¹ * X)) := by
    rw [mul_add, Matrix.mul_one, Matrix.mul_smul, mul_nonsing_inv_cancel_left _ _ hG]
  have h := hasDerivAt_det_one_add (G⁻¹ * X)
  have hlog := (Complex.hasDerivAt_log (z := (1 + (0 : ℂ) • (G⁻¹ * X)).det)
    (by simp)).comp 0 h
  simpa [localLogDet, factor, det_mul, hG.ne_zero, Function.comp_def] using hlog

end Matrix
