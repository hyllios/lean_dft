# memory: tests/acceptance/MatsubaraBasic.lean

## Purpose
Acceptance test (lean_dft#1, SPEC §2–§3): `rfl` pins of the five definitions (`heisIm`, `matsubaraGreen`,
`matsubaraTransform`, `fermionFreq`, `bosonFreq`) and the statements M1 (`heisIm_eq_exp`, `heisIm_zero`,
`heisIm_add`), M2 (`matsubaraGreen_sub_beta`, `tendsto_matsubaraGreen_nhdsLT_zero`), M3
(`cexp_fermionFreq`, `cexp_bosonFreq`). Imports `QM.Finite.Matsubara`.

## Invariants & Conventions
- Form `example <binders> : <statement> := name <explicit args>`: pins name, statement up to defeq and the
  explicit-argument order. Statements are identical to SPEC.md.
- Compiled with `lake env lean` after `lake build`; passes iff it compiles with no `sorry`.

## Decisions & Reasons
- `rfl` pins force the verbatim definitions, so held-out tests that compute with them stay meaningful.
- `hK` kept in the jump theorem although continuity does not need it (lets an eigen-expansion proof work).

## Pitfalls
- `rfl` pins break if the Builder uses `irreducible_def`, pattern matching, or `cexp` with a different
  elaboration; SPEC says plain `noncomputable def` with the given bodies.
