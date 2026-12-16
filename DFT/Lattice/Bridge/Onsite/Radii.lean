/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Onsite.Criterion

/-!
# Charge and spin in a local Nambu block

Subtract half the identity. The resulting block is the sum of
commuting charge and spin matrices, each squaring to the squared
length of its own three-vector times the identity.

## Main results

* `Moment.commute` separates the two commuting parts.
* `Moment.cross_sq` and `Moment.cross_trace` control their product.
-/

namespace DFT.Lattice.Bridge.Onsite

noncomputable section
open Real Matrix ComplexConjugate

def radius (p : ℝ) (a : ℂ) := √((p-1/2)^2 + ‖a‖^2)

lemma radius_nonneg (p : ℝ) (a : ℂ) : 0 ≤ radius p a := sqrt_nonneg _

lemma radius_sq (p : ℝ) (a : ℂ) :
    radius p a ^ 2 = (p-1/2)^2 + ‖a‖^2 := sq_sqrt (by positivity)

lemma defect_radius (p : ℝ) (a : ℂ) : defect p a = 1/4 - radius p a ^ 2 := by
  rw [radius_sq, defect]
  ring

structure Moment where
  p : ℝ
  a : ℂ
  s : ℝ
  z : ℂ

namespace Moment

variable (m : Moment)

def r := radius m.p m.a
def u := √(m.s^2 + ‖m.z‖^2)
def t := 1/4 - m.r^2 - m.u^2

lemma r_nonneg : 0 ≤ m.r := radius_nonneg _ _
lemma u_nonneg : 0 ≤ m.u := sqrt_nonneg _

def charge : Mat :=
  let d := (m.p : ℂ) - 1/2
  !![d,0,0,conj m.a; 0,d,-conj m.a,0; 0,-m.a,-d,0; m.a,0,0,-d]

def spin : Mat :=
  !![m.s,m.z,0,0; conj m.z,-m.s,0,0; 0,0,-m.s,-conj m.z; 0,0,-m.z,m.s]

def block : Mat := (1/2 : ℂ) • (1 : Mat) + (m.charge + m.spin)
def cross := m.charge * m.spin

lemma charge_herm : m.charge.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [charge]

lemma spin_herm : m.spin.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spin]

lemma commute : m.spin * m.charge = m.charge * m.spin := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [charge,spin] <;> ring

lemma charge_sq : m.charge * m.charge = (m.r : ℂ)^2 • (1 : Mat) := by
  rw [← Complex.ofReal_pow, r, radius_sq, ← Complex.normSq_eq_norm_sq,
    Complex.ofReal_add, Complex.normSq_eq_conj_mul_self]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [charge, Matrix.one_apply] <;> ring

lemma spin_sq : m.spin * m.spin = (m.u : ℂ)^2 • (1 : Mat) := by
  rw [← Complex.ofReal_pow, u, sq_sqrt (by positivity), ← Complex.normSq_eq_norm_sq,
    Complex.ofReal_add, Complex.normSq_eq_conj_mul_self]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [spin, Matrix.one_apply] <;> ring

lemma cross_herm : m.cross.IsHermitian := by
  rw [IsHermitian, cross, conjTranspose_mul, m.spin_herm.eq, m.charge_herm.eq, m.commute]

theorem cross_sq : m.cross * m.cross = ((m.r*m.u : ℝ) : ℂ)^2 • (1 : Mat) := by
  rw [cross, Matrix.mul_assoc, ← Matrix.mul_assoc m.spin, m.commute, Matrix.mul_assoc,
    m.spin_sq, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, m.charge_sq, smul_smul,
    Complex.ofReal_mul, mul_pow, mul_comm]

theorem cross_trace : m.cross.trace = 0 := by
  norm_num [trace, Matrix.diag, Fin.sum_univ_four, cross, charge, spin]

end Moment
end

end DFT.Lattice.Bridge.Onsite
