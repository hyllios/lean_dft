# memory: docs/ROADMAP.md

## Purpose
Living roadmap of lean_dft: strategy (fast finite-dimensional lane, slow continuum lane), status table of
tracks A–F, per-item status lines, next steps, working rhythm, plans for open items (§6) and a dated log.

## Invariants & Conventions
- Status marks: ✅ done, 🟡 partly done, ⬜ not started. Finished work is documented in the blueprint and
  MODULES.md; the roadmap keeps status, pointers and plans only.
- Log entries are dated (absolute dates) one-liners.

## Decisions & Reasons
- 2026-12-03: C4 is complete for M1–M8 in SPEC.md. Track C links to the finite-system proofs and the continuation theorem.
- 2026-12-08: K1 status updated to 🟡 with milestones 1, 2, 3a proved in `QM/ManyBody/Lattice/{Hubbard,LiebAttractive,HubbardParticleHole}.lean`; full K1 spin identification (`S = ½||A| − |B||`) remains open for the next issue (SPEC §7). Draft K1 with site-dependent U in the n↑n↓ form is false (SPEC D1).

## Pitfalls
- Several roles touch this file (Spec adds pointers, Builder updates status); edit lines in place rather
  than appending duplicates.
