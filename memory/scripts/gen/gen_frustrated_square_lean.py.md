# memory: scripts/gen/gen_frustrated_square_lean.py

## Purpose
SymPy script that generates `DFT/Lattice/Bridge/FrustratedSquareCertificates.lean` on stdout: exact leading-coefficient Krylov table certificates (`hstar_sqHop_N_i`, `hstar_sqHop_one/two/three`) for `N = 1, 2, 3` spinless fermions on the 4-cycle `sqG` with one negative bond (`t₀₁ = -p`, `t₁₂ = q`, `t₂₃ = r`, `t₃₀ = s`, `p, q, r, s > 0`).
- CLI flags: default emits the full module; `--only N i` emits one certificate; `--controls` runs mutation controls verifying determinants vanish or lose sign definiteness when bonds are cut, distances zeroed, or `t₀₁ = +p`.

## Invariants & Conventions
- Configurations are ordered lexicographically (`itertools.combinations(range(4), N)`); many-body hopping is `Γ(-hopM sqG t)` matching `DFT/Lattice/Fermions`.
- Each certificate verifies `t_table(A, w, d, ic) == t_from_powers(A, w, d, ic)` independently via exact Berkowitz determinants and checks that all polynomial coefficients in `p, q, r, s` share one sign.
- Emits folder-following Lean framing matching `docs/AGENTS.md` §2:
  `open DFT.Lattice.Fermions DFT.Lattice.GenericHK DFT.Lattice.Genericity DFT.Lattice.HK DFT.Lattice.KohnSham DFT.Lattice.PathSum DFT.Lattice.Spin DFT.Lattice.StrongPotential DFT.Lattice.TDDFT`, `open QM.Finite QM.ManyBody`, `namespace DFT.Lattice.Bridge`, `open Matrix`, `namespace Square` … `end Square`, `end DFT.Lattice.Bridge`.
- Reused by `scripts/ci/check_generated.sh`, which compares stdout byte-for-byte against `DFT/Lattice/Bridge/FrustratedSquareCertificates.lean`.

## Decisions & Reasons
- `N = 2` reuses `cfg`, `e`, and `hopSq` from `DFT.Lattice.Bridge.Square` / `SquareHopping` (`TWO` template), while `N = 1, 3` emit fresh `cfgN`, `posN`, `hopN`, and `gamma_cfgN`.
- Candidate potentials search `itertools.permutations((0, 1, 3, 7))` first for deterministic, compact integer tables.

## Pitfalls
- Never hand-edit `DFT/Lattice/Bridge/FrustratedSquareCertificates.lean` (including header `open`, `namespace`, or `end` lines): `scripts/ci/check_generated.sh` requires a byte-for-byte match.
- Both `HEADER` and the footer appended at the end of `emit_all` must stay synchronized for full runs and `--only` runs alike.
