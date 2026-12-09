# memory: tests/acceptance/HubbardLieb.lean

## Purpose
Acceptance test for K1 (SPEC §7, statements approved 2026-12-09). It imports `QM.ManyBody.Lattice.Lieb` and checks the following statements verbatim:
- `lieb_hubbard`
- `lieb_hubbard_const`
- `hubbardDimer_lieb`
- `hubbardPath3_lieb`

## Invariants & Conventions
- The explicit arguments are `ht hG htG A hA hU`. `A` is explicit; `t`, `G` and `U` are implicit.
