# memory: ForMathlib/Analysis/Matrix/ReflectionTraceNorm.lean

## Purpose
The trace-norm reflection inequality, the free-fermion form of Lieb's flux-phase reflection positivity (PRL 73, 2158 (1994)): for Hermitian `A`, `C` and `B` PosSemidef,
`2 Tr|[[A,B],[B,C]]| ≤ Tr|[[A,B],[B,−A]]| + Tr|[[−C,B],[B,C]]|`.

It is stated twice: as `sum_abs_eigenvalues_reflection_le` (eigenvalues) and as `trace_cfc_abs_reflection_le` (`cfc |·|`).

Other results:
- `IsHermitian.norm_det_add_I_smul_sq`: `‖det(H + i s)‖² = Π(λ² + s²)`, via `charpoly_eq` and `eval_charpoly`.
- `det_fromBlocks_mul_self`: `det [[P, G²], [G², Q]] = det P det Q det(1 − (G P⁻¹ G)(G Q⁻¹ G))`.
- `norm_det_reflection_sq_le`: the pointwise determinant inequality.
- `IsHermitian.pi_mul_sum_abs_eigenvalues` and `IsHermitian.trace_cfc_abs`.

## Decisions & Reasons
- The reflection that works is `C ↦ -A`, with no complex conjugation. Numerically, `B` must be PSD: the inequality fails for a general Hermitian `B` or for complex diagonal `B`.
- Positivity enters only through `G = CFC.sqrt B` with `Gᴴ = G`. With `X = G A'⁻¹ G`, the reflected blocks give `Y = −Xᴴ`.

## Pitfalls
- It needs `open scoped MatrixOrder ComplexOrder` for `CFC.sqrt` on matrices. `CFC.sqrt_nonneg` yields `0 ≤ _`; convert it with `nonneg_iff_posSemidef`.
