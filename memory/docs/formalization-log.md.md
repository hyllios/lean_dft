# memory: docs/formalization-log.md

## Purpose
Chronological engineering log recording proof architectures, Mathlib workarounds, and dated completion entries across the `lean_dft` formalization (spinless HK, continuum DFT, Klyachko, Marshall K3, Lieb K1 milestones 1–3a).

## Invariants & Conventions
- Append new dated entries at the bottom without rewriting historical notes (older entries intentionally preserve historical module names, documented in the top module-map header).
- Use absolute ISO dates (`YYYY-MM-DD`) and accurate current module paths for new entries.

## Decisions & Reasons
- Added the `2026-12-08` entry documenting K1 milestones 1, 2, and 3a (`Hubbard.lean`, `HubbardSector.lean`, `LiebReflection.lean`, `LiebAttractive.lean`, `HubbardParticleHole.lean`) and the key Lean proof choices (spin-space reflection positivity via `HermitianCFC`, vector-level occupation induction, algebraic 1D uniqueness, and factorized `phDn`).

## Pitfalls
- Keep file paths and declaration names synchronized with `docs/MODULES.md` and `docs/MAIN_RESULTS.md`.
