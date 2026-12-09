# memory: QM/ManyBody/Lattice/FluxPhasePlaquette.lean

## Purpose
The smallest instance of the ladder flux-phase theorem: one square with unit hopping moduli, at half filling.
- `fermiSeaEnergy_plaquettePi`: `E = -2√2`.
- `fermiSeaEnergy_plaquetteZero`: `E = -2`.
- `plaquette_flux_phase`: for every choice of phases, `E ≥ -2√2`.
- `fermiSeaEnergy_plaquettePi_lt_zero`: flux π beats flux 0 strictly.

## Decisions & Reasons
- Eigenvalues come from polynomial identities, with no charpoly computation:
  - `eigenvalues_sq_of_mul_self` (`T² = c ⇒ λ² = c`);
  - `eigenvalues_cube_of_mul_self` (`T³ = 4T ⇒ λ³ = 4λ`);
  - `sum_eigenvalues_sq` (`Σλ² = Re Tr T²`, via `trace_mul_eq_sum`).
- The matrix identities are proved by `fromBlocks_multiply` followed by entrywise `fin_cases`/`simp` on the explicit `!![...]` blocks.
