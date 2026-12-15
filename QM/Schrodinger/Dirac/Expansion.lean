/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Schrodinger.Dirac.Foldy
import QM.Schrodinger.Dirac.Pauli

/-! # The spin–orbit and Darwin parts of the electrostatic double commutator -/

namespace QM.Schrodinger.Dirac.Foldy

variable {R : Type*} [Ring R]

namespace Imag

variable (z : Imag R)

lemma spin_sub (a b : Fin 3 → R) :
    z.spin a - z.spin b = z.spin (fun i ↦ a i - b i) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [spin, Matrix.sub_apply, Matrix.of_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val',
      mul_sub] <;> abel

lemma scalar_sub (a b : R) : scalar a - scalar b = scalar (a - b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scalar]

lemma comm (a : Fin 3 → R) (V : R) :
    z.spin a * scalar V - scalar V * z.spin a =
      z.spin (fun i ↦ a i * V - V * a i) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [spin, scalar, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val', mul_zero, zero_mul,
      zero_add, add_zero, add_mul, sub_mul, mul_add, mul_sub, mul_assoc, z.move V,
      neg_mul, mul_neg] <;> abel

theorem square (p : Fin 3 → R) (h : ∀ i j, p i * p j = p j * p i) :
    z.spin p ^ 2 = scalar (dot p p) := by
  have hc : ∀ j, cross p p j = 0 := by
    intro j
    fin_cases j <;> simp [cross, h]
  rw [pow_two, product]
  simp_rw [hc, mul_zero]
  have hs : z.spin (fun _ ↦ 0) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [spin]
  rw [hs, add_zero]

private lemma darwin (p G F : Fin 3 → R)
    (h : ∀ j, p j * G j - G j * p j = -(z.i * F j)) :
    dot p (fun j ↦ -(z.i * G j)) - dot (fun j ↦ -(z.i * G j)) p =
      -(F 0 + F 1 + F 2) := by
  have he (j) : p j * -(z.i * G j) - -(z.i * G j) * p j = -F j := by
    rw [mul_neg, neg_mul, z.move, mul_assoc, ← neg_sub', ← mul_sub, h,
      mul_neg, z.twice, neg_neg]
  unfold dot
  rw [neg_add, neg_add, ← he, ← he, ← he]
  abel

private lemma orbit (p G : Fin 3 → R)
    (h : ∀ j k, p j * G k - G k * p j = p k * G j - G j * p k) (k : Fin 3) :
    z.i * cross p (fun j ↦ -(z.i * G j)) k - z.i * cross (fun j ↦ -(z.i * G j)) p k =
      -(cross G p k + cross G p k) := by
  have he (a b) :
      z.i * (p a * -(z.i * G b) - p b * -(z.i * G a)) -
      z.i * (-(z.i * G a) * p b - -(z.i * G b) * p a) =
      -(G a * p b - G b * p a + (G a * p b - G b * p a)) := by
    simp only [mul_sub, mul_neg, neg_mul, z.move (p a), z.move (p b), mul_assoc, z.twice, neg_neg]
    have hh : p a * G b = p b * G a - G a * p b + G b * p a :=
      sub_eq_iff_eq_add.mp (h a b)
    rw [hh]
    abel
  fin_cases k
  · exact he 1 2
  · exact he 2 0
  · exact he 0 1

/-- Ordered momentum and gradient give the spin–orbit sign. -/
theorem double_commutator (p G F : Fin 3 → R) (V : R)
    (hg : ∀ j, p j * V - V * p j = -(z.i * G j))
    (hf : ∀ j, p j * G j - G j * p j = -(z.i * F j))
    (hm : ∀ j k, p j * G k - G k * p j = p k * G j - G j * p k) :
    double (z.spin p) (scalar V) = scalar (-(F 0 + F 1 + F 2)) +
      z.spin (fun j ↦ -(cross G p j + cross G p j)) := by
  unfold double
  rw [z.comm, funext hg, product, product, add_sub_add_comm, scalar_sub, z.spin_sub,
    z.darwin p G F hf, funext (z.orbit p G hm)]

end Imag

end QM.Schrodinger.Dirac.Foldy
