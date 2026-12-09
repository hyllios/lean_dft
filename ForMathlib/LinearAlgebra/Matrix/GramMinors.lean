/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.LinearAlgebra.Matrix.DetCauchySchwarz
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Shifted Gram determinants from square minors

## Main results

* `Matrix.norm_det_one_add_gram_le_of_minors`: simultaneous bounds on square minors
  give a bound on the determinant of the shifted row Gram matrix, at every positive scale.
-/

namespace Matrix

open Finset Complex

private lemma det_one_add_eq_sum_principal {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (M : Matrix ι ι R) :
    (1 + M).det = ∑ s : Finset ι, (M.submatrix (Subtype.val : s → ι) Subtype.val).det := by
  let D := (detRowAlternating : (ι → R) [⋀^ι]→ₗ[R] R)
  rw [add_comm]
  change D (M.row + (1 : Matrix ι ι R).row) = _
  rw [D.map_add_univ]
  exact sum_congr rfl fun s _ => det_piecewise_one_eq_submatrix_det M s

private lemma principal_gram_det {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℂ)
    (s : Finset (Fin m)) (r : ℝ) :
    (((r : ℂ) • (B * Bᴴ)).submatrix (Subtype.val : s → Fin m) Subtype.val).det =
      ∑ J : {J : Finset (Fin n) // J.card = s.card},
        ((r ^ s.card * ‖(B.submatrix (s.orderEmbOfFin rfl) (J.val.orderEmbOfFin J.prop)).det‖ ^ 2
          : ℝ) : ℂ) := by
  let e := (s.orderIsoOfFin rfl).toEquiv
  let rows := B.submatrix (s.orderEmbOfFin rfl) id
  have he : (((B * Bᴴ).submatrix (Subtype.val : s → Fin m) Subtype.val).submatrix e e) =
      rows * rowsᴴ := by
    ext i j
    rfl
  change ((r : ℂ) • ((B * Bᴴ).submatrix (Subtype.val : s → Fin m) Subtype.val)).det = _
  rw [det_smul, ← det_submatrix_equiv_self e, he,
    det_mul_conjTranspose_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J _
  simp [rows, submatrix_submatrix, Fintype.card_coe]

/-- Comparison from all square minors, allowing arbitrary ranks and rectangular shapes. -/
theorem norm_det_one_add_gram_le_of_minors {m n : ℕ} (B C : Matrix (Fin m) (Fin n) ℂ)
    (h : ∀ (k : ℕ) (I : Fin k ↪ Fin m) (J : Fin k ↪ Fin n),
      ‖(B.submatrix I J).det‖ ≤ ‖(C.submatrix I J).det‖) {r : ℝ} (hr : 0 ≤ r) :
    ‖(1 + (r : ℂ) • (B * Bᴴ)).det‖ ≤ ‖(1 + (r : ℂ) • (C * Cᴴ)).det‖ := by
  let coeff (D : Matrix (Fin m) (Fin n) ℂ) := fun (s : Finset (Fin m))
      (J : {J : Finset (Fin n) // J.card = s.card}) =>
    r ^ s.card * ‖(D.submatrix (s.orderEmbOfFin rfl) (J.val.orderEmbOfFin J.prop)).det‖ ^ 2
  have expand (D : Matrix (Fin m) (Fin n) ℂ) :
      ‖(1 + (r : ℂ) • (D * Dᴴ)).det‖ = ∑ s, ∑ J, coeff D s J := by
    simp_rw [det_one_add_eq_sum_principal, principal_gram_det, ← Complex.ofReal_sum]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun J _ =>
        mul_nonneg (pow_nonneg hr _) (sq_nonneg _))]
  rw [expand B, expand C]
  refine sum_le_sum fun s _ => sum_le_sum fun J _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact pow_le_pow_left₀ (norm_nonneg _) (h _ _ _) 2

end Matrix
