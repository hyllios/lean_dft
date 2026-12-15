/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs

/-!
# Hilbert–Schmidt continuity of square roots of Gram matrices

## Main results

* `Matrix.gramRoot_sub_sq_le` proves the factor-two bound for squared distances
  by applying the absolute-value contraction to a self-adjoint block matrix.
-/

noncomputable section

namespace Matrix

open scoped MatrixOrder ComplexOrder

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma trace_pos_product {A B : Matrix m m ℂ} (ha : 0 ≤ A) (hb : 0 ≤ B) :
    0 ≤ (A * B).trace.re := by
  classical
  have hh := (nonneg_iff_posSemidef.mp hb).mul_mul_conjTranspose_same (CFC.sqrt A)
  have he := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have ht := hh.trace_nonneg
  rw [he, trace_mul_cycle, CFC.sqrt_mul_sqrt_self A ha] at ht
  exact (Complex.nonneg_iff.mp ht).1

open Classical in
private lemma abs_plus {A : Matrix m m ℂ} (ha : A.IsHermitian) :
    0 ≤ CFC.abs A + A := by
  rw [CFC.abs_add_self A ha.isSelfAdjoint, two_smul]
  exact add_nonneg (CFC.posPart_nonneg _) (CFC.posPart_nonneg _)

open Classical in
private lemma abs_minus {A : Matrix m m ℂ} (ha : A.IsHermitian) :
    0 ≤ CFC.abs A - A := by
  rw [CFC.abs_sub_self A ha.isSelfAdjoint, two_smul]
  exact add_nonneg (CFC.negPart_nonneg _) (CFC.negPart_nonneg _)

open Classical in
private lemma trace_abs {A B : Matrix m m ℂ} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    (A * B).trace.re ≤ (CFC.abs A * CFC.abs B).trace.re := by
  have h := trace_pos_product (abs_plus ha) (abs_minus hb)
  have g := trace_pos_product (abs_minus ha) (abs_plus hb)
  simp only [add_mul, mul_add, sub_mul, mul_sub, trace_add, trace_sub,
    Complex.add_re, Complex.sub_re] at h g
  linarith

open Classical in
private lemma abs_contraction {A B : Matrix m m ℂ} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    ((CFC.abs A - CFC.abs B) * (CFC.abs A - CFC.abs B)).trace.re ≤
      ((A - B) * (A - B)).trace.re := by
  simp only [sub_mul, mul_sub, trace_sub, Complex.sub_re, CFC.abs_mul_abs,
    star_eq_conjTranspose, ha.eq, hb.eq]
  linarith [trace_abs ha hb, trace_abs hb ha]

open Classical in
private lemma sqrt_star {A : Matrix m m ℂ} :
    (CFC.sqrt A)ᴴ = CFC.sqrt A :=
  (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq

omit [Fintype m] [Fintype n] in
private lemma blocks_nonneg [Finite m] [Finite n] {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) : 0 ≤ fromBlocks A 0 0 B := by
  classical
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  have h := (posSemidef_self_mul_conjTranspose (fromBlocks (CFC.sqrt A) 0 0 (CFC.sqrt B))).nonneg
  simpa only [fromBlocks_conjTranspose, conjTranspose_zero, sqrt_star, fromBlocks_multiply,
    Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, CFC.sqrt_mul_sqrt_self A ha,
    CFC.sqrt_mul_sqrt_self B hb] using h

open Classical in
/-- Positive square root of the row Gram matrix. -/
def gramRoot (X : Matrix m n ℂ) := CFC.sqrt (X * Xᴴ)

private def dilation (X : Matrix m n ℂ) := fromBlocks 0 X Xᴴ 0

omit [Fintype m] [Fintype n] in
private lemma dilation_hermitian (X : Matrix m n ℂ) : (dilation X).IsHermitian := by
  simp [IsHermitian, dilation, fromBlocks_conjTranspose]

open Classical in
private lemma abs_of_sq {A B : Matrix m m ℂ} (ha : A.IsHermitian)
    (hb : 0 ≤ B) (he : B * B = A * A) : CFC.abs A = B := by
  apply (CFC.sqrt_eq_iff (star A * A) B (star_mul_self_nonneg A) hb).2
  rw [star_eq_conjTranspose, ha.eq, he]

open Classical in
private lemma dilation_abs (X : Matrix m n ℂ) :
    CFC.abs (dilation X) = fromBlocks (gramRoot X) 0 0 (gramRoot Xᴴ) := by
  have hx := (posSemidef_self_mul_conjTranspose X).nonneg
  have hy := (posSemidef_self_mul_conjTranspose Xᴴ).nonneg
  refine abs_of_sq (dilation_hermitian X) (blocks_nonneg
    (CFC.sqrt_nonneg (X * Xᴴ)) (CFC.sqrt_nonneg (Xᴴ * Xᴴᴴ))) ?_
  unfold gramRoot
  rw [conjTranspose_conjTranspose] at hy ⊢
  simp only [dilation, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    CFC.sqrt_mul_sqrt_self _ hx, CFC.sqrt_mul_sqrt_self _ hy]

private lemma block_trace (A : Matrix m m ℂ) (B : Matrix n n ℂ)
    (X : Matrix m n ℂ) (Y : Matrix n m ℂ) :
    (fromBlocks A X Y B).trace = A.trace + B.trace := by
  simp [trace, Fintype.sum_sum_type]

theorem trace_gram_re (X : Matrix m n ℂ) :
    (X * Xᴴ).trace.re = ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
  simp [trace, Matrix.mul_apply, Complex.re_sum, Complex.sq_norm, Complex.mul_conj]

open Classical in
private lemma gramRoot_star (X : Matrix m n ℂ) : (gramRoot X)ᴴ = gramRoot X :=
  sqrt_star

open Classical in
private lemma gramRoot_diff (X Y : Matrix m n ℂ) :
    ((gramRoot X - gramRoot Y) * (gramRoot X - gramRoot Y)).trace.re =
      ∑ i, ∑ j, ‖(gramRoot X - gramRoot Y) i j‖ ^ 2 := by
  rw [← trace_gram_re, conjTranspose_sub, gramRoot_star, gramRoot_star]

/-- The row Gram square root is Lipschitz even at changes of rank. -/
theorem gramRoot_sub_sq_le (X Y : Matrix m n ℂ) :
    ∑ i, ∑ j, ‖(gramRoot X - gramRoot Y) i j‖ ^ 2 ≤
      2 * ∑ i, ∑ j, ‖(X - Y) i j‖ ^ 2 := by
  have h := abs_contraction (dilation_hermitian X) (dilation_hermitian Y)
  rw [dilation_abs, dilation_abs] at h
  simp only [dilation, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, neg_zero, add_zero] at h
  simp only [← sub_eq_add_neg, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    zero_add, add_zero, block_trace, Complex.add_re, ← conjTranspose_sub] at h
  rw [gramRoot_diff, gramRoot_diff, trace_mul_comm (X - Y)ᴴ, trace_gram_re] at h
  have hp : 0 ≤ ∑ i, ∑ j, ‖(gramRoot Xᴴ - gramRoot Yᴴ) i j‖ ^ 2 := by positivity
  linarith

end Matrix
