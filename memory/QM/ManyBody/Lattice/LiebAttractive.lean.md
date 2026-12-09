# memory: QM/ManyBody/Lattice/LiebAttractive.lean

## Purpose
Proves Lieb's attractive Hubbard theorem (E. H. Lieb, PRL 62, 1201 (1989), Theorem 1(b)) and its sanity instances in namespace `QM.ManyBody` (roadmap K1 milestone 2, `SPEC.md` §4 L1–L4).
- **L1** `hubbard_attractive_posDef`: on any finite connected graph `G` with real symmetric `t` nonzero on every edge, `U_x < 0` on every site, and `n ≤ M`, `upDnSector M n n` has a unique ground state spanned by `Ψ` with `(coeffMat n Ψ).PosDef`.
- **L2** `hubbard_attractive_unique_upDnSector`: `Module.finrank ℂ (eigenspaceOn (hubbardHam t U) (upDnSector M n n) E) = 1`.
- **L3** `hubbard_attractive_unique`: in the full `2n`-electron sector `numSector (M + M) (2 * n)`, the ground state is unique (`finrank = 1`) and is a spin singlet (`toFockCLM spinSq Ψ = 0`).
- **L4** `hubbardDimer_attractive`, `hubbardPath3_attractive`: proved instances on `pathGraph 2` (2-site dimer, `n = 1`) and `pathGraph 3` (3-site path, any `n ≤ 3`), instantiated directly from L3.

## Invariants & Conventions
- Holds on any connected graph (not necessarily bipartite) and allows nonzero diagonal site potentials `t x x` (`SPEC.md` D3).
- Covers edge fillings `n = 0` (vacuum) and `n = M` (fully filled) uniformly with `0 < n < M`.
- Ground-state spin singlet proof uses the doubly-occupied basis vector `Φ_α = |α↑ ∪ α↓⟩`: `S⁺ Φ_α = S⁻ Φ_α = S^z Φ_α = 0`, hence `S² Φ_α = 0`, and `⟨Φ_α, Ψ₀⟩ = (coeffMat n Ψ₀) α α > 0` rules out any positive `S²` eigenvalue on the 1D ground space.
- Unbalanced sectors `(a, b)` with `a + b = 2n`, `a ≠ n` are excluded by the spin-ladder norm identity `‖S⁻ φ‖² - ‖S⁺ φ‖² = (a - b) ‖φ‖²`: shifting a putative ground vector toward `(n, n)` with `S⁻` (when `a > n`) or `S⁺` (when `a < n`) preserves the energy and strictly contradicts `S⁺ Ψ₀ = S⁻ Ψ₀ = 0` (or exhausts `a > M` / `b > M`).

## Decisions & Reasons
- Proves L4 instances strictly by applying `hubbard_attractive_unique` with `SimpleGraph.connected_pathGraph_add_one` rather than matrix evaluation / `decide`, keeping build time small and satisfying `SPEC.md` §4.
- Uses `IsHermitian.eigenvectorBasis` on the restricted sector submatrix to decompose `numSector (M + M) (2 * n)` orthogonally across `(a, 2n - a)` sectors without needing a separate spectral theorem on submodules.

## Pitfalls
- Signatures of L1–L4 are checked positionally in `tests/acceptance/HubbardLiebAttractive.lean`; do not change binder order or explicitness.
- When decomposing `numSector (M + M) (2 * n)` into `upDnSector M a (2 * n - a)`, handle `a > M` or `2 * n - a > M` explicitly via `upDnSector_eq_bot_of_gt` before invoking `sectorSubmatrix_ground`.

## Later changes (2026-12-09, K1)
- The helper lemmas used by `Lieb.lean` were made public: the inner-product and ladder lemmas, `projUp`, `sum_projUp`, `inner_upDnSector_eq_zero_of_ne`, `eigen_gt_of_up_gt` and `eigen_gt_of_dn_gt`.
- `projUp_mem_upDnSector` and `sum_projUp` now take any `numSector (M + M) N`.
- The `eigen_gt_*` lemmas now take a base sector `(n₁, n₂)` with an order hypothesis. The L3 call sites pass `le_rfl`.
