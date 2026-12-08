# memory: tests/acceptance/HubbardLiebAttractive.lean

## Purpose
Acceptance test (lean_dft#5, K1 milestone 2; SPEC §4). Imports `QM.ManyBody.Lattice.LiebAttractive`,
`open scoped ComplexOrder`. L1 `hubbard_attractive_posDef` (ground space of sector (n,n) = span Ψ with
`coeffMat n Ψ` PosDef), L2 `hubbard_attractive_unique_upDnSector`, L3 `hubbard_attractive_unique`
(2n-electron sector, finrank 1, S² Ψ = 0), L4 `hubbardDimer_attractive`, `hubbardPath3_attractive`.

## Invariants & Conventions
- L1–L3 explicit args `ht hG hGt hU hn`; `t` symmetric, nonzero on edges of connected `G`, `U_x < 0`.
- Statements identical to SPEC.md and to the held-out restatements.

## Decisions & Reasons
- PosDef (L1) is tested because K1 (next issue) needs it for the spin identification.
- L4 instances: dimer `!![0,-1;-1,0]`, U = -4; path `!![0,-1,0;-1,0,-1;0,-1,0]`, U = `![-1,-2,-3]`
  (site-dependent), all n ≤ 3. Must be proved from L3, not computed (no decide on Fock matrices).

## Pitfalls
- `numSector (2 + 2) 2` and `numSector (3 + 3) (2 * n)`: the `M + M` form must match `Fock (M + M)`.
