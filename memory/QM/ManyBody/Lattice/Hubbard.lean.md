# memory: QM/ManyBody/Lattice/Hubbard.lean

## Purpose
Core finite Fock-space Hubbard model, spin algebra, particle-number/spin sectors, and spectral ground-state predicates in namespace `QM.ManyBody` (roadmap K1 milestone 1, `SPEC.md` §2–§3).
- Verbatim §2 definitions (checked by `rfl`): `hubbardHam`, `hubbardHamPH`, `numUp`, `numDn`, `spinPlus`, `spinMinus`, `spinZ`, `spinSq`, `numSector`, `upDnSector`, `IsGroundEnergyOn`, `eigenspaceOn`, `coeffMat`.
- H1–H2: `hubbardHam_isHermitian`, `hubbardHamPH_isHermitian`, `hubbardHam_const`, `hubbardHamPH_eq`.
- H3: `numTot_eq_numUp_add_numDn`, `spinZ_isHermitian`, `spinMinus_eq_conjTranspose`, `spinSq_isHermitian`, `spinPlus_mul_spinMinus_sub`, `spinSq_eq`, plus ladder commutators `numUp_mul_spinPlus`, `numDn_mul_spinPlus_add`, `numUp_mul_spinMinus_add`, `numDn_mul_spinMinus`, `commute_numUp_spinSq`, `commute_numDn_spinSq`.
- H4: `hubbardHam_commute_numUp`, `hubbardHam_commute_numDn`, `hubbardHam_commute_spinPlus`, `hubbardHam_commute_spinMinus`, `hubbardHam_commute_spinSq` (all valid for arbitrary real `t` and `U`, without symmetry assumptions).
- H5: `mem_numSector_iff`, `mem_upDnSector_iff`.

## Invariants & Conventions
- Hopping sign: `H = ∑_{x,y,σ} t_{xy} c†_{xσ} c_{yσ} + ∑_x U_x n_{x↑} n_{x↓}` (no leading minus sign; `CONVENTIONS.md` §A).
- Spin-orbital layout: `Fock (M + M)` with `upM x = Fin.castAdd M x` and `dnM x = Fin.natAdd M x` from `QM/ManyBody/Spin.lean`.
- `hubbardHamPH t U` uses `(n_{x↑} - 1/2)(n_{x↓} - 1/2)`, differing from `hubbardHam` by the diagonal shift `-U_x / 2` and scalar `(∑ U_x) / 4`.
- `coeffMat n Ψ α β = Ψ (spinConf α.1 β.1)` with `Conf M n = {s : Finset (Fin M) // s.card = n}`.
- Layering: lives in `QM/ManyBody/Lattice`; depends only on `QM/ManyBody/{Spin,Number,OneBody}` and Mathlib.

## Decisions & Reasons
- Proves the general CAR one-body commutator `hop_commutator` (`[c†_a c_b, c†_c c_d] = δ_{bc} c†_a c_d - δ_{ad} c†_c c_b`) once and reuses it across H3 and H4, keeping conservation laws independent of `t.IsSymm`.
- Exports the ladder/spin-number commutation lemmas (`numUp_mul_spinPlus`, `commute_numUp_spinSq`, etc.) for reuse in `LiebAttractive.lean` when ruling out unbalanced sectors.

## Pitfalls
- All 13 §2 definitions here are checked by `rfl` and H1–H5 signatures by positional calls in `tests/acceptance/HubbardModel.lean` and `tests/acceptance/HubbardSpin.lean`; never alter bodies or binder explicitness.
- `ContinuousLinearMap` algebraic simp lemmas in Lean 4.36 use `_root_.mul_apply_eq_comp`, `_root_.add_apply`, `_root_.sub_apply`, `_root_.smul_apply`, `_root_.one_apply_eq_self` (the old `ContinuousLinearMap.*` names are deprecated).
- Keep `t` arbitrary (not `t.IsSymm`) in H4; `hubbardHam_commute_*` must hold for non-symmetric `t`.
