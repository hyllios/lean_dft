# memory: tests/acceptance/HubbardParticleHole.lean

## Purpose
Acceptance test (lean_dft#5, K1 milestone 3a; SPEC §5). Imports `QM.ManyBody.Lattice.HubbardParticleHole`.
`rfl` pins of `sublatticeSign` and `phDn` (entrywise); P1 `phDn_mul_conjTranspose`; P2 `phDn_ann_upM`,
`phDn_ann_dnM` (c_{x↓} ↦ ε_A(x) c†_{x↓}), `phDn_numUp`, `phDn_numDn` (N↓ ↦ M - N↓), `phDn_spinPlus`
(staggered pair creation); P3 `phDn_spinOneBody`, `phDn_hubbardHamPH` (U ↦ -U); P4
`phDn_mem_upDnSector_iff` ((a, b) ↦ (a, M - b)).

## Invariants & Conventions
- Conjugation written `phDn A * X * (phDn A)ᴴ` (left-associated).
- `hbip : ∀ x y, t x y ≠ 0 → (x ∈ A ↔ y ∉ A)` forces `t_xx = 0`.

## Decisions & Reasons
- `phDn_mulVec_single` deliberately has no visible test; the held-out file
  `HubbardHalfFillingSector.lean` uses it.
- Only the PH-symmetric form is tested for P3; the n↑n↓ form picks up `Σ U_x n_{x↑}` (SPEC D1).

## Pitfalls
- P3 is false with site potentials (diagonal t): keep `hbip`.
