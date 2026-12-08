# memory: tests/HubbardLiebTests.lean

## Purpose
Unit and regression tests for `lean_dft#5` (K1 milestones 1, 2, 3a) covering `QM/ManyBody/Lattice/{Hubbard,LiebAttractive,HubbardParticleHole}.lean`.
- Environment and standard-axiom audit (`Lean.collectAxioms`) checking all 45 SPEC §2–§5 declarations (including `phDn_mulVec_single`) exist under `QM.ManyBody` and depend only on `propext`, `Classical.choice`, `Quot.sound`.
- Edge cases beyond the acceptance tests: non-symmetric hopping for H4 conservation laws, non-bipartite `K_3` with nonzero diagonal site potentials at all even fillings `2n` (`SPEC.md` D3), vacuum (`n = 0`) and full filling (`n = 2`) for L1 (`PosDef`).
- Explicit basis-vector evaluation of `phDn_mulVec_single` on `M = 2`, odd-`M` half-filled sector bijection `(a, 3 - a) ↦ (a, a)` (`SPEC.md` D2), and the repulsive-to-attractive bridge combining P3 (`phDn_hubbardHamPH`) with H2 (`hubbardHamPH_eq`) and L1 (`hubbard_attractive_posDef`).

## Invariants & Conventions
- Lives in `tests/` (outside `QM/` so library exports and `docs/MODULES.md` are unaffected, and outside Spec-owned `tests/acceptance/`).
- Must compile cleanly with `lake env lean tests/HubbardLiebTests.lean` producing zero errors and zero warnings.

## Decisions & Reasons
- Tests the exact bridge from repulsive `hubbardHamPH t U` (`U > 0`, bipartite `t`) to attractive `hubbardHam` with diagonal shift `+U_x / 2` to verify milestone 3a connects seamlessly into milestone 2 for the follow-up full-K1 issue (`SPEC.md` §7).

## Pitfalls
- Uses `liftCoreM <| collectAxioms n` inside `run_cmd` (matching `scripts/ci/AxiomCheck.lean` in Lean 4.36); keep the expected declaration list synchronized if SPEC declarations change.
