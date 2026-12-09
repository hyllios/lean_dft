/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.Lattice.FluxPhaseReflection

/-!
# Reflection of a complex pair-hopping term

Resolving a creation operator into two Hermitian observables permits an arbitrary
phase on each cut bond. The two reflected couplings depend only on its magnitude.

## Main results

* `pairHopping_reflection` compares a complex transfer amplitude with its two
  positive-modulus reflected amplitudes.
-/

namespace QM.ManyBody

open Matrix Complex
open scoped MatrixOrder ComplexOrder
variable {ι : Type*} [Fintype ι]
private abbrev Sq (ι : Type*) := Matrix ι ι ℂ

/-- Pair transfer and its adjoint with conjugate amplitudes. -/
def pairTransfer (C W : Sq ι) (z : ℂ) : Sq ι :=
  z • (C * W * Cᴴ) + star z • (Cᴴ * W * C)

/-- A Hermitian quadrature of the transfer operator. -/
private def quadOp (C : Sq ι) (u : ℂ) : Sq ι := u • C + star u • Cᴴ

omit [Fintype ι] in
private lemma quad_hermitian (C : Sq ι) (u : ℂ) : (quadOp C u).IsHermitian := by
  simp [quadOp, Matrix.IsHermitian, conjTranspose_add, conjTranspose_smul, add_comm]

private lemma quad_pair (C W : Sq ι) (u v : ℂ) :
    quadOp C u * W * quadOp C v + quadOp C (I * u) * W * quadOp C (I * v) =
      (2 : ℂ) • pairTransfer C W (u * star v) := by
  simp only [quadOp, pairTransfer, star_mul', Complex.star_def, conj_I,
    conj_conj, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    smul_add]
  match_scalars <;> ring_nf <;> simp [Complex.I_sq] <;> ring

private lemma trace_pair (C W : Sq ι) (u v : ℂ) :
    (W * quadOp C v * Wᴴ * quadOp C u).trace.re +
      (W * quadOp C (I * v) * Wᴴ * quadOp C (I * u)).trace.re =
      2 * (Wᴴ * pairTransfer C W (u * star v)).trace.re := by
  have rotate (X Y : Sq ι) : (W * Y * Wᴴ * X).trace = (Wᴴ * (X * W * Y)).trace := by
    rw [Matrix.mul_assoc (W * Y), trace_mul_comm]
    simp only [Matrix.mul_assoc]
  simp only [rotate, ← Complex.add_re, ← trace_add, ← Matrix.mul_add, quad_pair, Matrix.mul_smul,
    trace_smul, smul_eq_mul, Complex.mul_re]
  norm_num

open Classical in
/-- The polar factors give two reflected trials with cut amplitude `‖z‖`
for every complex physical cut amplitude `z`, including zero. -/
theorem pairHopping_reflection (W C : Sq ι) (z : ℂ) :
    let L := CFC.sqrt (W * Wᴴ)
    let R := CFC.sqrt (Wᴴ * W)
    2 * (Wᴴ * pairTransfer C W z).trace.re ≤
      (Lᴴ * pairTransfer C L (‖z‖ : ℂ)).trace.re +
      (Rᴴ * pairTransfer C R (‖z‖ : ℂ)).trace.re := by
  let L := CFC.sqrt (W * Wᴴ)
  let R := CFC.sqrt (Wᴴ * W)
  let u := exp (z.arg * I)
  have hl : Lᴴ = L := (CFC.sqrt_nonneg _).posSemidef.1.eq
  have hr : Rᴴ = R := (CFC.sqrt_nonneg _).posSemidef.1.eq
  have hu : u * star u = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_exp_ofReal_mul_I]
    norm_num
  have hz : (‖z‖ : ℂ) * u = z := norm_mul_exp_arg_mul_I z
  have h (u v : ℂ) := spatialReflection_trace_le W (quad_hermitian C u) (quad_hermitian C v)
  have hsum := add_le_add (h u 1) (h (I * u) (I*1))
  have hl' (a : ℂ) := trace_pair C L a a
  have hr' (a : ℂ) := trace_pair C R a a
  rw [hl] at hl'
  rw [hr] at hr'
  have hc := trace_pair C W u 1
  simp only [star_one, mul_one] at hc hl' hr' hsum
  change _ ≤ ((L * _ * L * _).trace.re + (R * _ * R * _).trace.re) +
    ((L * _ * L * _).trace.re + (R * _ * R * _).trace.re) at hsum
  have ht : 2 * (Wᴴ * pairTransfer C W u).trace.re ≤
      (L * pairTransfer C L 1).trace.re + (R * pairTransfer C R 1).trace.re := by
    have hh := hl' u
    rw [hu] at hh
    have hh' := hr' 1
    simp only [star_one, mul_one] at hh'
    linarith
  have scale (X : Sq ι) (a : ℂ) :
      (Xᴴ * pairTransfer C X ((‖z‖ : ℂ) * a)).trace.re =
      ‖z‖ * (Xᴴ * pairTransfer C X a).trace.re := by
    have hh : pairTransfer C X ((‖z‖ : ℂ)*a) = (‖z‖ : ℂ) • pairTransfer C X a := by
      simp only [pairTransfer, smul_add, smul_smul, star_mul', Complex.star_def, conj_ofReal, mul_comm]
    rw [hh, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  change _ ≤ (Lᴴ * _).trace.re + (Rᴴ * _).trace.re
  have sw := scale W u
  rw [hz] at sw
  have sl := scale L 1
  have sr := scale R 1
  simp only [mul_one] at sl sr
  rw [sw, sl, sr, hl, hr]
  nlinarith [mul_le_mul_of_nonneg_left ht (norm_nonneg z)]

end QM.ManyBody
