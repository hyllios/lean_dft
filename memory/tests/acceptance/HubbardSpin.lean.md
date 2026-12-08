# memory: tests/acceptance/HubbardSpin.lean

## Purpose
Acceptance test (lean_dft#5, K1 milestone 1; SPEC §2–§3). Imports `QM.ManyBody.Lattice.Hubbard`.
`rfl` pins of `spinPlus`, `spinMinus`, `spinZ`, `spinSq`; H3 (`numTot_eq_numUp_add_numDn`,
`spinZ_isHermitian`, `spinMinus_eq_conjTranspose`, `spinPlus_mul_spinMinus_sub` = `[S⁺,S⁻] = 2S^z`,
`spinSq_eq` = `S⁻S⁺ + S^z S^z + S^z`); H4 (`hubbardHam_commute_{numUp,numDn,spinPlus,spinMinus,spinSq}`,
explicit args `t U`).

## Invariants & Conventions
- Same `example … := name args` form; statements identical to SPEC.md.
- H4 has no symmetry hypothesis on `t` (true for any real `t`, checked numerically).

## Decisions & Reasons
- `S²` defined symmetrically; `spinSq_eq` gives the ladder form used in L3 and K1.

## Pitfalls
- Type ascriptions `(… : FockOp (M + M))` are needed: `M` cannot be inferred otherwise.
