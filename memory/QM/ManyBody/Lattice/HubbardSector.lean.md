# memory: QM/ManyBody/Lattice/HubbardSector.lean

## Purpose
Spectral sector restriction and Hilbert–Schmidt matrix-space representation of the balanced Hubbard sector `upDnSector M n n` in namespace `QM.ManyBody` (helper for `LiebReflection.lean` and `LiebAttractive.lean`).
- Ground-state infrastructure: `hermitian_ground_data` (variational bound, equality-to-eigenvector characterization, and existence of a nonzero ground vector from `QM.Finite.groundEnergy`), `sectorSubmatrix`, `sectorSubmatrix_ground` (ground energy on `upDnSector M a b` whenever `H` is Hermitian and commutes with `numUp`, `numDn`), and `mem_upDnSector_of_commute`.
- Single-spin `n`-particle operators on `Conf M n`: `hopMatC t n` (Hermitian hopping matrix), `occMat n x` (diagonal site-occupation projector), and `hopMatC_swap_ne_zero` (nonvanishing of nearest-neighbour hop matrix elements when `t x y ≠ 0`).
- Matrix-space intertwiner: `fromCoeffMat n`, `liebOp t U n W = K * W + W * K + ∑ x, (U x : ℂ) • (L_x * W * L_x)`, Hilbert–Schmidt norm/inner-product identities (`norm_sq_eq_trace_coeffMat`, `inner_eq_trace_coeffMat`), and `coeffMat_hubbardHam`.

## Invariants & Conventions
- Sign convention for `spinConf α β = α.map upM ∪ β.map dnM`: all spin-up indices precede all spin-down indices (`upM x < dnM y`), so single-spin hops act independently on `α` and `β` without cross-spin Jordan–Wigner signs, yielding `K * W + W * Kᵀ = K * W + W * K` for real symmetric `t`.
- `K = hopMatC t n` has real entries (from real symmetric `t` and integer Jordan–Wigner signs `±1`), so `Kᵀ = K` and `Kᴴ = K`.
- `occMat n x` is diagonal with entries `0` or `1`, hence Hermitian and idempotent.
- Layering: lives in `QM/ManyBody/Lattice`; imports `QM.Finite.Gibbs` and `QM.ManyBody.Lattice.Hubbard` (no `DFT` imports).

## Decisions & Reasons
- Split out of `LiebAttractive.lean` so every file stays well under the 1000-line hygiene limit and `LiebReflection.lean` can work purely on `Matrix (Conf M n) (Conf M n) ℂ` without Fock-space boilerplate.
- Reuses `QM.Finite.groundEnergy` and Mathlib's `Matrix.PosSemidef` / `algebraMap_le_of_le_spectrum` instead of duplicating finite-dimensional Rayleigh–Ritz proofs.

## Pitfalls
- `Matrix.IsSymm.apply` gives `t y x = t x y` (watch argument order when proving `hopMatC_transpose`).
- `star_dotProduct x y` is `star x ⬝ᵥ y = star (star y ⬝ᵥ x)`, so turning `star (star z ⬝ᵥ (A *ᵥ z))` into `star (A *ᵥ z) ⬝ᵥ z` requires `(star_dotProduct (A *ᵥ z) z).symm`.
- `sectorSubmatrix_ground` requires `a ≤ M` and `b ≤ M` so `Conf M a × Conf M b` is `Nonempty`.
