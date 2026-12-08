# memory: tests/acceptance/HubbardModel.lean

## Purpose
Acceptance test (lean_dft#5, K1 milestone 1; SPEC §2–§3). Imports `QM.ManyBody.Lattice.Hubbard`.
`rfl` pins of `hubbardHam`, `hubbardHamPH`, `numUp`, `numDn`, `numSector`, `upDnSector`, `eigenspaceOn`,
`coeffMat` (entrywise), `IsGroundEnergyOn` (`Iff.rfl`); then H1 (`hubbardHam_isHermitian`,
`hubbardHamPH_isHermitian`), H2 (`hubbardHam_const`, `hubbardHamPH_eq`), H5 (`mem_numSector_iff`,
`mem_upDnSector_iff`).

## Invariants & Conventions
- Form `example <binders> : <statement> := name <explicit args>`; statements identical to SPEC.md.
- Type-checked against the sorry-mock on main 6ecf21d (scratch only).

## Decisions & Reasons
- `rfl` pins force the verbatim definitions, so held-out tests computing with them stay meaningful.
- `hubbardHam_const` ties the new operator to the existing `spinOneBody + hubbardOp`.

## Pitfalls
- `IsGroundEnergyOn` is a `Prop` def: pinned by `Iff.rfl`, not `rfl` on `=`.
- `coeffMat` pin is entrywise (`coeffMat n Ψ α β = …`) to avoid funext/eta issues.
