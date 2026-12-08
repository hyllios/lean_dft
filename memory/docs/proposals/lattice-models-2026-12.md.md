# memory: docs/proposals/lattice-models-2026-12.md

## Purpose
Proposal for exact lattice-model results K1–K4 (Lieb's Hubbard theorem, Nagaoka, Marshall/Lieb–Mattis,
Hubbard-dimer functional): status line, draft statements, order of work, references.

## Invariants & Conventions
- Hubbard convention `H = Σ t_xy c†c + Σ U_x n↑n↓` (no minus sign in front of t), as in CONVENTIONS.md §A.
- Draft statements are proposals; approved/specified statements live in SPEC.md of the work item.

## Decisions & Reasons
- 2026-12-08 (lean_dft#5): K1 draft corrected and milestones 1, 2, 3a proved (`QM/ManyBody/Lattice/{Hubbard,HubbardSector,LiebReflection,LiebAttractive,HubbardParticleHole}.lean`). Site-dependent U requires the particle–hole symmetric
  form `Σ U_x (n↑-½)(n↓-½)`; the n↑n↓ form fails (4-cycle, U = (1,1,20,20): triplet ground state).
  `|Λ|` even dropped. Full K1 spin identification is the next issue (SPEC §7).
- `DFT/Lattice/Basic/SingleParticle.lean` cannot be imported from `QM/ManyBody/Lattice` (layering).

## Pitfalls
- Do not restore "N = |Λ| even" or the n↑n↓ form with site-dependent U in the K1 statement.
