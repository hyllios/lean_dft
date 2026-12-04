# memory: scripts/gen/gen_hubbard_sym_lean.py

## Purpose
SymPy script that generates `DFT/Lattice/Spin/HubbardCertificates.lean`: exact Krylov-determinant certificates for total-density generic Hohenberg–Kohn (`hubbard_dimer_generic_hk_ae`, `hubbard_triangle_generic_hk_ae`) on the two-electron (`S_z = 0`, one spin-up and one spin-down) Hubbard dimer and triangle (`t = 1`, `U = 4`, spin-independent potential).

## Invariants & Conventions
- Configuration `(a, b)` (up on `a`, down on `b`) has index `a * M + b`. Sectors are singlet (`true`, `PS`) and triplet (`false`, `PT`).
- Deterministic integer witness potentials `v0` are found with `random.seed(1)` and `v[0] = 0`; changing search order or seed alters the generated Lean file and breaks byte-for-byte reproducibility.
- Writes directly to `Path(__file__).resolve().parents[2] / "DFT/Lattice/Spin/HubbardCertificates.lean"` (used by `scripts/ci/check_generated.sh`, which copies the script into a scratch tree).
- Emits folder-following Lean framing matching `docs/AGENTS.md` §2: `open DFT.Lattice.Genericity DFT.Lattice.HK`, `open QM.Finite`, `namespace DFT.Lattice.Spin` … `end DFT.Lattice.Spin`.
- Every generated `lemma` is prefixed with `-- heartbeats: ...` + `set_option maxHeartbeats 4000000 in` to satisfy `scripts/ci/check_hygiene.py --strict`.

## Decisions & Reasons
- Manual proofs (`rigidS_D`, `noGS_D`, `RD`, `hubbard_dimer_generic_hk_ae`, `rigidS_Tr`, `rigidT_Tr`, `RTr`, `hubbard_triangle_generic_hk_ae`) are embedded in `MANUAL_D` / `MANUAL_T` so the entire target module is regenerated reproducibly from one script.
- Distinct `Bᵀ K_c` matrices are deduplicated by value (swapped singlet configurations coincide), while configurations outside the sector (`P c c = 0`) get `0`.

## Pitfalls
- Never hand-edit `DFT/Lattice/Spin/HubbardCertificates.lean` (e.g., during namespace renames): `scripts/ci/check_generated.sh` diffs the generated output byte-for-byte against the committed file and fails CI on any drift.
- Top-level code executes immediately on script invocation (no `if __name__ == "__main__"` guard); do not import this module in tests—run it as a subprocess inside a scratch copy tree.
