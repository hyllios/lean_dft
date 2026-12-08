# memory: QM.lean

## Purpose
Generated root import file for the `QM` library, re-exporting all modules under `QM/` (including `QM.Finite.Matsubara`, `QM.Green.Matsubara`, and the K1 Hubbard/Lieb modules `QM.ManyBody.Lattice.{Hubbard,HubbardParticleHole,HubbardSector,LiebAttractive,LiebReflection}`).

## Invariants & Conventions
- Module imports stay sorted alphabetically to match `lake exe mk_all` output.
- Regenerate or verify with `lake exe mk_all` whenever modules under `QM/` are added, renamed, or removed.

## Decisions & Reasons
- Registered the five K1 Hubbard/Lieb modules in alphabetical order inside `QM/ManyBody/Lattice/` so `lake build QM`, `AxiomCheck.lean`, and `lake exe checkdecls` pick them up without diverging from `lake exe mk_all`.

## Pitfalls
- Forgetting to register a new `QM/**` module here omits it from `lake build QM`, `AxiomCheck.lean`, and `lake exe checkdecls`.
