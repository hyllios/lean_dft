/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.LinearAlgebra.Matrix.CauchyBinet
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# A Cauchy–Schwarz inequality for determinants

For complex matrices `F : n × m` and `K : m × n`,
`|det (F K)|² ≤ det (F F†) · det (K† K)`.

By Cauchy–Binet, `det (F K) = Σ_S det F_{·,S} det K_{S,·}` and `det (F F†) = Σ_S |det F_{·,S}|²`,
`det (K† K) = Σ_S |det K_{S,·}|²`; the inequality is the Cauchy–Schwarz inequality for these sums.
With `F = [1 | X]` and `K = [1 ; -Y]` it gives `|det (1 - X Y)|² ≤ det (1 + X X†) det (1 + Y† Y)`.

## Main results

* `Matrix.det_mul_conjTranspose_eq_sum`, `Matrix.det_conjTranspose_mul_eq_sum`: the Gram
  determinants as sums of squared minors.
* `Matrix.norm_det_mul_sq_le`: `‖det (F K)‖² ≤ (det (F F†)).re (det (K† K)).re`.
* `Matrix.norm_det_one_sub_mul_sq_le`: `‖det (1 - X Y)‖² ≤ (det (1 + X X†)).re (det (1 + Y† Y)).re`.
-/

namespace Matrix

open Finset ComplexConjugate

variable {n m : ℕ}

/-- The `n × n` minor of `F` on the columns `S`. -/
private abbrev colMinor (F : Matrix (Fin n) (Fin m) ℂ) (S : {S : Finset (Fin m) // S.card = n}) :
    ℂ :=
  (F.submatrix id (S.1.orderEmbOfFin S.2)).det

/-- **Gram determinant (rows)**: `det (F F†) = Σ_S |det F_{·,S}|²`. -/
theorem det_mul_conjTranspose_eq_sum (F : Matrix (Fin n) (Fin m) ℂ) :
    (F * Fᴴ).det = ∑ S : {S : Finset (Fin m) // S.card = n},
      ((‖(F.submatrix id (S.1.orderEmbOfFin S.2)).det‖ ^ 2 : ℝ) : ℂ) := by
  rw [det_mul_eq_sum_det_mul_det]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← conjTranspose_submatrix, det_conjTranspose, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

/-- **Gram determinant (columns)**: `det (K† K) = Σ_S |det K_{S,·}|²`. -/
theorem det_conjTranspose_mul_eq_sum (K : Matrix (Fin m) (Fin n) ℂ) :
    (Kᴴ * K).det = ∑ S : {S : Finset (Fin m) // S.card = n},
      ((‖(K.submatrix (S.1.orderEmbOfFin S.2) id).det‖ ^ 2 : ℝ) : ℂ) := by
  rw [det_mul_eq_sum_det_mul_det]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← conjTranspose_submatrix, det_conjTranspose, Complex.star_def, mul_comm,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **Cauchy–Schwarz for determinants**: `|det (F K)|² ≤ det (F F†) det (K† K)`. -/
theorem norm_det_mul_sq_le (F : Matrix (Fin n) (Fin m) ℂ) (K : Matrix (Fin m) (Fin n) ℂ) :
    ‖(F * K).det‖ ^ 2 ≤ (F * Fᴴ).det.re * (Kᴴ * K).det.re := by
  set a : {S : Finset (Fin m) // S.card = n} → ℝ :=
    fun S => ‖(F.submatrix id (S.1.orderEmbOfFin S.2)).det‖
  set b : {S : Finset (Fin m) // S.card = n} → ℝ :=
    fun S => ‖(K.submatrix (S.1.orderEmbOfFin S.2) id).det‖
  have hF : (F * Fᴴ).det.re = ∑ S, a S ^ 2 := by
    rw [det_mul_conjTranspose_eq_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun S _ => Complex.ofReal_re _
  have hK : (Kᴴ * K).det.re = ∑ S, b S ^ 2 := by
    rw [det_conjTranspose_mul_eq_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun S _ => Complex.ofReal_re _
  have hle : ‖(F * K).det‖ ≤ ∑ S, a S * b S := by
    rw [det_mul_eq_sum_det_mul_det]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp [a, b]
  rw [hF, hK]
  calc ‖(F * K).det‖ ^ 2 ≤ (∑ S, a S * b S) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ ≤ (∑ S, a S ^ 2) * ∑ S, b S ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- `|det (1 - X Y)|² ≤ det (1 + X X†) det (1 + Y† Y)`. -/
theorem norm_det_one_sub_mul_sq_le (X Y : Matrix (Fin n) (Fin n) ℂ) :
    ‖(1 - X * Y).det‖ ^ 2 ≤ (1 + X * Xᴴ).det.re * (1 + Yᴴ * Y).det.re := by
  set e : Fin (n + n) ≃ Fin n ⊕ Fin n := finSumFinEquiv.symm
  set F : Matrix (Fin n) (Fin (n + n)) ℂ := (fromCols 1 X).submatrix id e
  set K : Matrix (Fin (n + n)) (Fin n) ℂ := (fromRows 1 (-Y)).submatrix e id
  have h1 : F * K = 1 - X * Y := by
    simp only [F, K, submatrix_mul_equiv, fromCols_mul_fromRows, submatrix_id_id, mul_one,
      mul_neg]
    abel
  have h2 : F * Fᴴ = 1 + X * Xᴴ := by
    simp only [F, conjTranspose_submatrix, submatrix_mul_equiv,
      conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows, submatrix_id_id,
      conjTranspose_one, mul_one]
  have h3 : Kᴴ * K = 1 + Yᴴ * Y := by
    simp only [K, conjTranspose_submatrix, submatrix_mul_equiv,
      conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows, submatrix_id_id,
      conjTranspose_one, one_mul, conjTranspose_neg, neg_mul_neg]
  have := norm_det_mul_sq_le F K
  rwa [h1, h2, h3] at this

end Matrix
