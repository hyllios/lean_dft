/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Onsite.Radii

/-!
# Two invariants of the local fluctuation matrix

For a compressed projector R the fluctuation R minus R squared is
positive. Its first two traces determine the unordered charge and
spin radii. Positivity on the upper eigenspace of the mixed term
bounds the sum of those radii.

## Main results

* `Moment.first` and `Moment.second` extract the symmetric polynomials.
* `Moment.bound` is the local sum bound.
-/

namespace DFT.Lattice.Bridge.Onsite
namespace Moment

noncomputable section
open Real Matrix
open scoped ComplexOrder

variable (m : Moment)

def noise := m.block - m.block * m.block

lemma noise_eq : m.noise = (m.t : ℂ) • (1 : Mat) - (2 : ℂ) • m.cross := by
  rw [noise, block, cross, t]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, m.commute, m.charge_sq, m.spin_sq]
  push_cast
  module

theorem first : m.noise.trace = ((4*m.t : ℝ) : ℂ) := by
  rw [noise_eq, trace_sub, trace_smul, trace_smul, cross_trace, trace_one]
  norm_num
  ring

theorem second :
    (m.noise * m.noise).trace = ((4*m.t^2 + 16*(m.r*m.u)^2 : ℝ) : ℂ) := by
  rw [noise_eq]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, m.cross_sq, trace_sub, trace_smul, m.cross_trace, trace_one, smul_eq_mul]
  norm_num
  ring

private def test := ((m.r*m.u : ℝ) : ℂ) • (1 : Mat) + m.cross

private lemma test_sq :
    (m.test * m.test).trace = ((8*(m.r*m.u)^2 : ℝ) : ℂ) := by
  simp only [test, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, m.cross_sq, trace_add, trace_smul, m.cross_trace,
    trace_one, smul_eq_mul]
  norm_num
  ring

private lemma test_eigen :
    m.noise * m.test = ((m.t-2*(m.r*m.u) : ℝ) : ℂ) • m.test := by
  rw [noise_eq, test]
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, m.cross_sq]
  push_cast
  module

theorem bound (hp : m.noise.PosSemidef) : m.r + m.u ≤ 1/2 := by
  have hr := m.r_nonneg
  have hu := m.u_nonneg
  have ht : 0 ≤ m.t := by
    have hh := hp.trace_nonneg
    rw [first, Complex.zero_le_real] at hh
    linarith
  have hs : 0 ≤ m.t - 2*(m.r*m.u) := by
    rcases eq_or_ne (m.r*m.u) 0 with hz | hn
    · simpa [hz]
    have hh := (hp.conjTranspose_mul_mul_same m.test).trace_nonneg
    have he : m.test.IsHermitian := by
      rw [IsHermitian, test, conjTranspose_add, conjTranspose_smul, m.cross_herm.eq]
      simp
    rw [he.eq, Matrix.mul_assoc, test_eigen, Matrix.mul_smul, trace_smul, test_sq, smul_eq_mul,
      ← Complex.ofReal_mul, Complex.zero_le_real] at hh
    exact nonneg_of_mul_nonneg_left hh (mul_pos (by norm_num) (sq_pos_of_ne_zero hn))
  unfold t at hs
  nlinarith

end
end Moment

end DFT.Lattice.Bridge.Onsite
