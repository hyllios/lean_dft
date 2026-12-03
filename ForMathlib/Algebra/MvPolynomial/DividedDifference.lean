/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Eval.Coeff
import ForMathlib.GroupTheory.Perm.ReducedWord

/-!
# Adjacent divided differences on multivariate polynomials

## Main results

* `MvPolynomial.adjacentDividedDifference_mul_sub` gives the divided-difference identity
  without division in the coefficient ring.
-/

namespace MvPolynomial

variable {R : Type*} [CommRing R]

private noncomputable def swapPath {r : ℕ} (t : Equiv.Perm.AdjacentPair r) (k : Fin r) :
    Polynomial (MvPolynomial (Fin r) R) :=
  if k = t.val.1 then Polynomial.C (X t.val.2) + Polynomial.X
  else if k = t.val.2 then Polynomial.C (X t.val.1) - Polynomial.X
  else Polynomial.C (X k)

/-- Integral divided difference for one adjacent pair. Along the path
`(xⱼ + T, xᵢ - T)`, the endpoints at zero and at `xᵢ - xⱼ` exchange the pair.
`Polynomial.divX` removes the constant term before dividing by `T`. -/
noncomputable def adjacentDividedDifference {r : ℕ} (t : Equiv.Perm.AdjacentPair r)
    (p : MvPolynomial (Fin r) R) : MvPolynomial (Fin r) R :=
  let q := eval₂Hom (Polynomial.C.comp C) (swapPath t) p
  q.divX.eval (X t.val.1 - X t.val.2)

/-- The path formula gives the integral divided difference on every polynomial. -/
theorem adjacentDividedDifference_mul_sub {r : ℕ} (t : Equiv.Perm.AdjacentPair r)
    (p : MvPolynomial (Fin r) R) :
    adjacentDividedDifference t p * (X t.val.1 - X t.val.2) =
      p - rename (Equiv.swap t.val.1 t.val.2) p := by
  let i := t.val.1
  let j := t.val.2
  let δ : MvPolynomial (Fin r) R := X i - X j
  let q := eval₂Hom (Polynomial.C.comp C) (swapPath (R := R) t)
  have he : (Polynomial.evalRingHom δ).comp q = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro z; simp [q]
    · intro k
      by_cases hi : k = i <;> by_cases hj : k = j <;>
        simp_all [q, swapPath, δ, i, j]
  have hz : (Polynomial.evalRingHom 0).comp q = (rename (Equiv.swap i j)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro z; simp [q]
    · intro k
      by_cases hi : k = i <;> by_cases hj : k = j <;>
        simp_all [q, swapPath, Equiv.swap_apply_def, i, j]
  have hp := congrArg (Polynomial.eval δ) (Polynomial.divX_mul_X_add (q p))
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.coeff_zero_eq_eval_zero] at hp
  change _ + ((Polynomial.evalRingHom 0).comp q) p = ((Polynomial.evalRingHom δ).comp q) p at hp
  rw [he, hz] at hp
  exact eq_sub_of_add_eq hp

@[simp] theorem adjacentDividedDifference_X_left {r : ℕ} (t : Equiv.Perm.AdjacentPair r) :
    adjacentDividedDifference t (X t.val.1 : MvPolynomial (Fin r) R) = 1 := by
  have hx : (Polynomial.X : Polynomial (MvPolynomial (Fin r) R)).divX = 1 := by
    simpa using (Polynomial.divX_X_pow (R := MvPolynomial (Fin r) R) (n := 1))
  simp [adjacentDividedDifference, swapPath, Polynomial.divX_add, hx]

end MvPolynomial
