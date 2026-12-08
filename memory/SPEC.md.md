# memory: SPEC.md

## Purpose
Specification of lean_dft#5 (roadmap K1, Lieb's theorem), milestones 1, 2 and 3a; the full K1 statement
is recorded in §7 for the next issue. Fixes verbatim definitions (§2: `hubbardHam`, `hubbardHamPH`,
`numUp/Dn`, `spinPlus/Minus/Z/Sq`, `numSector`, `upDnSector`, `IsGroundEnergyOn`, `eigenspaceOn`,
`coeffMat`, `sublatticeSign`, `phDn`) and statements:
- H1–H5 (module `QM/ManyBody/Lattice/Hubbard.lean`): Hermiticity, the two interaction forms, spin algebra,
  conservation laws (any real t), sectors as supports;
- L1–L4 (`LiebAttractive.lean`): `hubbard_attractive_posDef` (coeffMat PosDef), `..._unique_upDnSector`,
  `hubbard_attractive_unique` (2n sector, S² = 0), dimer/path instances; args `ht hG hGt hU hn`;
- P1–P4 (`HubbardParticleHole.lean`): unitarity, operator transforms, `phDn_hubbardHamPH`
  (U ↦ -U for bipartite t), sector map (a, b) ↦ (a, M - b).
The Matsubara spec (lean_dft#1) is in git history, commit 9353e61.

## Invariants & Conventions
- Statements byte-identical to `tests/acceptance/Hubbard*.lean` and to the held-out restatements
  (`LiebAttractiveSz.lean`, `HubbardHalfFillingSector.lean` in the heldout dir).
- All files type-checked against a sorry-mock (§2 verbatim) on main 6ecf21d; the mock lives in scratch only.
- Every numerical claim (D1 counterexamples, reference energies, random tests) from scratch scripts
  (`ed_hubbard.py`, `confirm_c4.py`, `check_star.py`, `check_spec.py`, `check_instances.py`).

## Decisions & Reasons
- D1: issue draft (site-dependent U in n↑n↓ form) is FALSE: C4 with U = (1,1,20,20) gives a triplet
  ground state E₀ = -2.478808 below the singlet -2.437908; K_{1,4} gives a doublet below the S = 3/2
  quartet. K1 is stated for `hubbardHamPH` (site-dependent U > 0) plus `lieb_hubbard_const`.
- D2: no even-|Λ| assumption (route of §7 works for all M). D3: attractive theorem for general t.
- Split: K1 too big for one issue; issue text allows milestones 1–2 now, K1 next. 3a (phDn) added
  because it is self-contained and needed by K1.
- §7 route avoids Lieb's U → ∞ limit: unique ground state in each sector (a, M - a) via phDn + L1,
  spin identified by overlap with singlet-pair reference states.
- No spec-hold: deviations go to Miguel for approval on the MR (AGENTS.md §4).

## Pitfalls
- `hbip` forces t_xx = 0; P3 is false with site potentials.
- In the n↑n↓ form phDn gives an extra `Σ U_x n_{x↑}` (up-spin potential): why D1 fails.
- L3's S = 0 needs W_αα > 0 (positivity), not just uniqueness in (n, n).
- `phDn_mulVec_single` has no visible test on purpose (held-out only).
