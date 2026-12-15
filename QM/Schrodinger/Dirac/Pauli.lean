/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FinCases

/-! # The Pauli product with noncommuting vector components -/

namespace QM.Schrodinger.Dirac.Foldy

variable {R : Type*} [Ring R]

/-- An imaginary unit commuting with the operator algebra. -/
structure Imag (R : Type*) [Ring R] where
  i : R
  central : ∀ a, a * i = i * a
  sq : i * i = -1

/-- Scalar spin matrix. -/
def scalar (a : R) : Matrix (Fin 2) (Fin 2) R := !![a, 0; 0, a]

/-- Ordered dot product. -/
def dot (a b : Fin 3 → R) := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

/-- Ordered cross product. -/
def cross (a b : Fin 3 → R) :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

namespace Imag

variable (z : Imag R)

/-- Pauli matrices contracted with three operators, in the standard spin basis. -/
def spin (a : Fin 3 → R) : Matrix (Fin 2) (Fin 2) R :=
  !![a 2, a 0 - z.i * a 1; a 0 + z.i * a 1, -a 2]

lemma move (x y : R) : x * (z.i * y) = z.i * (x * y) := by
  rw [← mul_assoc, z.central, mul_assoc]

lemma twice (x : R) : z.i * (z.i * x) = -x := by
  rw [← mul_assoc, z.sq, neg_one_mul]

set_option maxHeartbeats 600000 in -- heartbeats: multiply out all four noncommutative entries
theorem product (a b : Fin 3 → R) :
    z.spin a * z.spin b = scalar (dot a b) + z.spin (fun j ↦ z.i * cross a b j) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [
      spin, Fin.isValue, Fin.zero_eta, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, Fin.sum_univ_two,
      Matrix.cons_val_one, mul_add, sub_mul, mul_assoc, z.move (a 0), z.move (a 1),
      z.twice, sub_neg_eq_add, scalar, dot, cross, Nat.succ_eq_add_one, Nat.reduceAdd,
      Matrix.cons_val, mul_sub, neg_sub, Matrix.add_apply, Fin.mk_one, z.move (a 2),
      mul_neg, zero_add, add_mul, neg_mul, neg_neg] <;>
    noncomm_ring

end Imag

end QM.Schrodinger.Dirac.Foldy
