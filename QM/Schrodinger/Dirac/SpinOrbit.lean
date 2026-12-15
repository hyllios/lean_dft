/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Schrodinger.Dirac.Expansion
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! # The positive block in physical units through order 1/c² -/

namespace QM.Schrodinger.Dirac.Foldy

variable {R : Type*} [Ring R]

namespace Imag

variable (z : Imag R)

private lemma signs (a : R) (b : Fin 3 → R) :
    scalar (-a) + z.spin (fun j ↦ -(b j + b j)) = -(scalar a + 2 * z.spin b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [two_mul, Matrix.neg_apply, Matrix.add_apply, scalar, spin,
      Matrix.of_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val', mul_neg,
      mul_add] <;> abel

/-- Mass–velocity, Darwin and spin–orbit contributions before division by 8c². -/
def correction (p G F : Fin 3 → R) :=
  -(scalar (dot p p) ^ 2) + (scalar (F 0 + F 1 + F 2) + 2 * z.spin (cross G p))

lemma fourth (p G F : Fin 3 → R) (V : R)
    (hp : ∀ i j, p i * p j = p j * p i)
    (hg : ∀ j, p j * V - V * p j = -(z.i * G j))
    (hf : ∀ j, p j * G j - G j * p j = -(z.i * F j))
    (hm : ∀ j k, p j * G k - G k * p j = p k * G j - G j * p k) :
    D (z.spin p) (scalar V) 4 0 0 = 32 * z.correction p G F := by
  change -(32 * z.spin p ^ 4) - 32 * double (z.spin p) (scalar V) = _
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, z.square p hp,
    z.double_commutator p G F V hg hf hm, z.signs, correction, mul_add, mul_neg,
    mul_neg, sub_neg_eq_add]

variable [Algebra ℝ R]

private lemma coeff_mul (n : ℕ) (A : Two R) : (n : Two R) * A = (n : ℝ) • A := by
  rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]

/-- Evaluate the even positive block through degree four and restore energy units. -/
noncomputable def positive (c : ℝ) (P V : Two R) :=
  c ^ 2 • (D P V 0 0 0 + (1 / (4 * c)) ^ 2 • D P V 2 0 0 +
    (1 / (4 * c)) ^ 4 • D P V 4 0 0)

/-- Static Pauli Hamiltonian. For scalar multiplication by a potential, G is the
gradient and the sum of F is the Laplacian. This is a formal coefficient identity. -/
theorem pauli (c : ℝ) (hc : 0 < c) (p G F : Fin 3 → R) (V : R)
    (hp : ∀ i j, p i * p j = p j * p i)
    (hg : ∀ j, p j * V - V * p j = -(z.i * G j))
    (hf : ∀ j, p j * G j - G j * p j = -(z.i * F j))
    (hm : ∀ j k, p j * G k - G k * p j = p k * G j - G j * p k) :
    positive c (z.spin p) (scalar V) =
      c ^ 2 • (1 : Two R) + (scalar V + (1 / 2 : ℝ) • scalar (dot p p)) +
      (1 / (8 * c ^ 2)) • z.correction p G F := by
  have h2 : D (z.spin p) (scalar V) 2 0 0 =
      (16 : ℝ) • scalar V + (8 : ℝ) • scalar (dot p p) := by
    change 16 * scalar V + 8 * z.spin p ^ 2 = _
    rw [z.square p hp]
    exact congrArg₂ (· + ·) (coeff_mul 16 _) (coeff_mul 8 _)
  have h4 : D (z.spin p) (scalar V) 4 0 0 = (32 : ℝ) • z.correction p G F := by
    rw [z.fourth p G F V hp hg hf hm]
    exact coeff_mul 32 _
  have h0 : D (z.spin p) (scalar V) 0 0 0 = 1 := rfl
  rw [positive, h0, h2, h4]
  simp only [smul_add, smul_smul]
  rw [show c ^ 2 * ((1 / (4 * c)) ^ 2 * 16) = 1 by field_simp; norm_num,
    show c ^ 2 * ((1 / (4 * c)) ^ 2 * 8) = 1 / 2 by field_simp; norm_num,
    show c ^ 2 * ((1 / (4 * c)) ^ 4 * 32) = 1 / (8 * c ^ 2) by field_simp; norm_num,
    one_smul]

end Imag

end QM.Schrodinger.Dirac.Foldy
