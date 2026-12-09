# memory: QM/ManyBody/Lattice/HubbardParticleHole.lean

## Purpose
Implements the partial (down-spin) bipartite particle–hole transformation `phDn A` and proves its algebraic and Hamiltonian identities in namespace `QM.ManyBody` (roadmap K1 milestone 3a, `SPEC.md` §2 & §5 P1–P4).
- Verbatim §2 definitions (checked by `rfl`): `sublatticeSign`, `phDn`.
- **P1**: `phDn_mul_conjTranspose` (unitarity), `phDn_conjTranspose_mul`, `phDn_mulVec_single` (explicit basis action on `|u↑ ∪ v↓⟩`).
- **P2**: `phDn_ann_upM`, `phDn_cre_upM`, `phDn_ann_dnM` (`Φ_A c_{x↓} Φ_A† = ε_A(x) c†_{x↓}`), `phDn_cre_dnM`, `phDn_num_upM`, `phDn_num_dnM`, `phDn_numUp`, `phDn_numDn`, `phDn_spinPlus` (maps `S⁺` to the `η`-pairing operator `∑_x ε_A(x) c†_{x↑} c†_{x↓}`).
- **P3**: `phDn_spinOneBody` (bipartite hopping invariance for real symmetric `t` with `t x y ≠ 0 → (x ∈ A ↔ y ∉ A)`) and `phDn_hubbardHamPH` (`Φ_A H_PH(t, U) Φ_A† = H_PH(t, -U)`).
- **P4**: `phDn_mem_upDnSector_iff` (`Φ_A` maps `upDnSector M a b` bijectively onto `upDnSector M a (M - b)` for `b ≤ M`).

## Invariants & Conventions
- `sublatticeSign A x = if x ∈ A then (1 : ℂ) else -1`.
- Matrix entry convention: `(phDn A) w' w` puts the phase `∏ x ∈ v', (-1)^(x : ℕ) * sublatticeSign A x` on the target down-spin set `v' = vᶜ`, matching `(-1)^x` cancellation against `QM.ManyBody.particleHole` (`P c_x P = (-1)^x c†_x` from `QM/ManyBody/ParticleHole.lean`).
- Uses `hubbardHamPH` (not `hubbardHam`) in P3 because site-dependent `U_x` changes sign cleanly only in the particle–hole symmetric form `(n_{x↑} - 1/2)(n_{x↓} - 1/2)` (`SPEC.md` D1).
- Bipartite hypothesis `∀ x y, t x y ≠ 0 → (x ∈ A ↔ y ∉ A)` automatically implies `t x x = 0` (no diagonal site potential).

## Decisions & Reasons
- Factors `phDn A` on factorized states `spinTens f g` as `id` on spin-up and `diagSign A * particleHole` on spin-down, proving operator identities cleanly on tensor products via `ext_of_mulVec_tens` without redoing Jordan–Wigner sign calculations from scratch.
- Reuses `QM.ManyBody.ParticleHole` (`particleHole_mul_self`, `particleHole_ann_particleHole`) and `QM.ManyBody.Spin` (`spinTens`, `ann_upM_mulVec_tens`, `ann_dnM_mulVec_tens`).

## Pitfalls
- `sublatticeSign` and `phDn` are checked by `rfl` and P1–P4 (including `phDn_mulVec_single`) by positional calls in acceptance/held-out tests; never change definitions or binder order.
- Note that `phDn A` is unitary (`phDn A * (phDn A)ᴴ = 1`) rather than necessarily Hermitian/involutive when `diagSign A` does not commute with `particleHole`; always use `(phDn A)ᴴ` for the inverse.
- `Matrix.mulVec_single` produces `MulOpposite.op 1 • col _ _`, which simplifies via `MulOpposite.smul_eq_mul_unop`, `MulOpposite.unop_op`, `mul_one`.

## Later changes (2026-12-09, K1)
- `dnPhase` and `phDn_mulVec` are now public, with docstrings, because `Lieb.lean` computes the action of `phDn` on singly occupied states with them.
