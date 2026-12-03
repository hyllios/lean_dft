# memory: docs/ROADMAP.md

## Purpose
Living roadmap of lean_dft: strategy (fast finite-dimensional lane, slow continuum lane), status table of
tracks A–F, per-item status lines, next steps, working rhythm, plans for open items (§6) and a dated log.

## Invariants & Conventions
- Status marks: ✅ done, 🟡 partly done, ⬜ not started. Finished work is documented in the blueprint and
  MODULES.md; the roadmap keeps status, pointers and plans only.
- Log entries are dated (absolute dates) one-liners.

## Decisions & Reasons
- 2026-12-03 (Spec, lean_dft#1): the C4 line points to SPEC.md and the planned modules
  `QM/Finite/Matsubara`, `QM/Green/Matsubara`; status stays ⬜ until the Builder's proofs merge (the Builder
  flips it and adds the log line).

## Pitfalls
- Several roles touch this file (Spec adds pointers, Builder updates status); edit lines in place rather
  than appending duplicates.
