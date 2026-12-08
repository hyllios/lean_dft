# memory: QM.lean

## Purpose
Generated root import file for the `QM` library, re-exporting all modules under `QM/` (including `QM.Finite.Matsubara`, `QM.Green.Matsubara`, and the K1 Hubbard/Lieb modules `QM.ManyBody.Lattice.{Hubbard,HubbardParticleHole,HubbardSector,LiebAttractive,LiebReflection}`).

## Invariants & Conventions
- Module imports stay sorted alphabetically to match `lake exe mk_all` output.
- Regenerate or verify with `lake exe mk_all` whenever modules under `QM/` are added, renamed, or removed.

## Pitfalls
- Forgetting to register a new `QM/**` module here omits it from `lake build QM`, `AxiomCheck.lean`, and `lake exe checkdecls`.
