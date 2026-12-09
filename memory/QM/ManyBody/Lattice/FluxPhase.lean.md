# memory: QM/ManyBody/Lattice/FluxPhase.lean

## Purpose
Lieb's flux-phase theorem for free electrons at half filling.
- `fermiSeaEnergy T := Re Tr cfc (min · 0) T`. It equals `Σ min(ε_k, 0)` and `(Re Tr T − Tr|T|)/2`.
- `fermiSeaEnergy_reflection`: `2E([[A,B],[B,C]]) ≥ E([[A,B],[B,−A]]) + E([[−C,B],[B,C]]) + Re Tr(A + C)` for `B ≥ 0`.
- Ladder: `legHop n t` (path, amplitude `t j` at entry `(j, j+1)`), `ladderHop tL tR r`, `piFluxLadder t r`.
- `ladder_flux_phase`: if `‖tR j‖ = ‖tL j‖` on every bond `j + 1 < n`, the π-flux ladder has energy at most that of every phase choice.

## Decisions & Reasons
- Energy invariances are proved through equality of characteristic polynomials (`eigenvalues_eq_eigenvalues_iff`):
  - gauge (`fermiSeaEnergy_gauge`, diagonal unit phases), via `charpoly_mul_comm`;
  - block swap (`fermiSeaEnergy_fromBlocks_swap`), via `charpoly_reindex`.
- The gauge phases are `legPhase t j = Π_{k<j} e^{i arg t_k}`. The right leg's gauge `ψ_j = φ_j e^{i arg r_j}` makes the rungs `|r_j|`.
- The gauged right-leg amplitudes are only controlled on real bonds (`j + 1 < n`), hence `legHop_congr`.

## Pitfalls
- The Hubbard (U ≠ 0) version and general planar graphs (faces cut by a mirror) are not covered.
- The theorem allows any rung moduli, including zero.
