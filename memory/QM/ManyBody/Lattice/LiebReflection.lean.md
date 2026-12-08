# memory: QM/ManyBody/Lattice/LiebReflection.lean

## Purpose
Matrix-space spin-space reflection positivity and Perron–Frobenius uniqueness core for Lieb's attractive Hubbard theorem in namespace `QM.ManyBody` (helper for `LiebAttractive.lean`).
- `absMat W := cfc (fun x : ℝ => |x|) W` via `ForMathlib.Analysis.Matrix.HermitianCFC`.
- Reflection positivity: `trace_mul_herm_mul_le_abs` (`Re Tr(W L W L) ≤ Re Tr(|W| L |W| L)` for Hermitian `W, L`) and `liebOp_abs_eq` (for `U_x < 0` and a Hermitian ground matrix `W` of `liebOp t U n`, `absMat W` is also a ground matrix).
- Perron–Frobenius dichotomy: `liebOp_posDef_or_zero` (every `PosSemidef` ground matrix `R` on a connected graph with `t x y ≠ 0` on edges is either `0` or `PosDef`).
- Ground-space structure: `liebOp_hermitian_posDef_or_neg` (every nonzero Hermitian ground matrix is `PosDef` or `-PosDef`) and `liebOp_exists_posDef_unique` (the complex ground space of `liebOp t U n` is spanned by a single `PosDef` matrix `W₀`).

## Invariants & Conventions
- Uses `U_x < 0` strictly at every site so that equality in `∑_x U_x ‖L_x R^{1/2} v‖² = 0` (from `v ∈ ker R`) forces `R L_x v = 0` for every site `x`, and then `R K v = 0`.
- Connectedness enters exclusively through `QM.ManyBody.spinExchange_induction` (reused from K3 `SpinExchange.lean`) combined with `hopMatC_swap_ne_zero`.
- Does not require `G` to be bipartite or `t` to have zero diagonal (allows arbitrary diagonal site potentials per `SPEC.md` D3).

## Decisions & Reasons
- Avoids forming a `Finset.prod` of `Matrix` values (which lacks a `CommMonoid` instance in Mathlib) by inducting on `s : Finset (Fin M)` on scaled vectors `fun β => (∏ x ∈ s, (occF x β : ℂ)) * v β` to isolate single configuration basis vectors `Pi.single α 1`.
- Proves 1D uniqueness of Hermitian ground matrices algebraically without topology: given `W₀.PosDef` and Hermitian ground `X`, choosing `r = (X α α).re / (W₀ α α).re` makes `(X - r • W₀) α α = 0`, contradicting definiteness unless `X = r • W₀`.
- Separates Hermitian and anti-Hermitian parts of an arbitrary complex ground matrix `W` using `liebOp_conjTranspose` (since `K`, `L_x`, and `U_x` are real symmetric/Hermitian).

## Pitfalls
- Never do `rw [absMat_eq_sum hW, self_eq_sum hW]` directly in a goal where `hW` depends on `W`; bind `set b := hW.eigenvectorBasis` and `set lam := hW.eigenvalues` first to avoid dependent-type motive errors.
- Avoid `congr 1` inside `Finset.sum_congr` over nested matrix/dotProduct sums (causes WHNF heartbeat spikes); use explicit `congrArg` and `calc` steps.
