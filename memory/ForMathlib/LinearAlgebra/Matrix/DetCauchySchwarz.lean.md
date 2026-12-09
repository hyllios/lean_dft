# memory: ForMathlib/LinearAlgebra/Matrix/DetCauchySchwarz.lean

## Purpose
A Cauchy–Schwarz inequality for determinants of complex matrices:
- `norm_det_mul_sq_le`: `‖det (F K)‖² ≤ re det (F Fᴴ) · re det (Kᴴ K)`.
- `norm_det_one_sub_mul_sq_le`: `‖det (1 - X Y)‖² ≤ re det (1 + X Xᴴ) · re det (1 + Yᴴ Y)`.
- `det_mul_conjTranspose_eq_sum`, `det_conjTranspose_mul_eq_sum`: the Gram determinants as sums of squared minors.

## Decisions & Reasons
- The proof uses the repository's `det_mul_eq_sum_det_mul_det` (Cauchy–Binet, `Fin` indices) instead of determinant monotonicity, which Mathlib lacks.
- `F = [1 | X]` is built with `fromCols`, reindexed by `finSumFinEquiv.symm`.
