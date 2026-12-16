# memory: ForMathlib/Analysis/InnerProductSpace/BottomSpectrum.lean

## Purpose
Pure-Mathlib spectral-bottom results for an unbounded self-adjoint operator `A : H →ₗ.[ℂ] H` on a complex Hilbert space `H` with quadratic form bounded below by `E`:
- `ForMathlib.re_inner_self`: `(⟪v, v⟫_ℂ).re = ‖v‖ ^ 2`.
- `ForMathlib.exists_sub_smul_eq`: for `c < E`, `A - c • 1` is surjective onto `H`.
- `ForMathlib.inner_apply_symm`: symmetry `⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ` on `A.domain`.
- `ForMathlib.two_mul_norm_sq_le`: key resolvent estimate `2 ‖x - y‖² ≤ Re⟪x, A x⟫ - E ‖x‖²` when `(A - (E - 1)) y = x`.
- `ForMathlib.exists_approx_eigen_bottom`: constructs normalized approximate eigenvectors at `E` when `E` is the form infimum.
- `ForMathlib.exists_subseq_weak_tendsto` and `ForMathlib.separableSpace_Lp_two`: weak sequential compactness in the right-slot convention `⟪g, ψ n⟫ → ⟪g, ψ⟫` and separability of `L²` for countably generated s-finite measures.
- `ForMathlib.mem_domain_of_weak_approx_eigen`: weak limits of approximate eigenvectors lie in `A.domain` and are eigenvectors with eigenvalue `E`.

## Invariants & Conventions
- Must import only `ForMathlib` and `Mathlib` (never `Physlib`, `QuantumInfo`, or `PhyslibAlpha`); enforced by `scripts/ci/check_layers.py`.
- Uses Mathlib's `LinearPMap.instStar` (`IsSelfAdjoint A ↔ A† = A`), `IsSelfAdjoint.dense_domain`, `IsSelfAdjoint.isClosed`, `LinearPMap.adjoint_isFormalAdjoint`, `LinearPMap.mem_adjoint_domain_of_exists`, `LinearPMap.adjoint_apply_eq`, `AntilipschitzWith.isClosed_range`, and `Submodule.topologicalClosure_eq_top_iff`.
- Preserves all declaration names, namespace (`ForMathlib`), and statements verbatim (referenced by `Attainment.lean`, `QM/Schrodinger/HVZ/*`, `DFT/Continuum/Coulomb/*`, and `blueprint/src/chapters/hvz.tex`). Do not alter statements without human approval.
- Inner product is antilinear in the first slot (`⟪·, ·⟫_ℂ`).

## Decisions & Reasons
- Proves `exists_sub_smul_eq` directly from Mathlib's closed-graph and adjoint API without copying Physlib's spectral-theory machinery (`regularityDomain`, `resolventSet`, `realNumericalRange`): coercivity `(E - c) ‖x‖ ≤ ‖T x‖` makes `(x, A x) ↦ A x - c x` uniformly continuous and antilipschitz on the complete closed graph `A.graph`, so `T.range` is closed; any vector orthogonal to `T.range` lies in `A†.domain = A.domain` with `A z = c z`, forcing `z = 0` since `c < E`; thus `T.range = ⊤`.
- Proves `inner_apply_symm` directly from `LinearPMap.adjoint_isFormalAdjoint hA.dense_domain` and `LinearPMap.isSelfAdjoint_def.mp hA`.

## Pitfalls
- Any change to line count or docstring title invalidates `docs/MODULES.md`; re-run `python3 scripts/ci/gen_module_index.py`.
- Keep the module free of `Physlib` imports even if a shorter proof exists via Physlib's `resolventSet_eq_regularityDomain`.
