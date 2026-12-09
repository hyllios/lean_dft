# memory: QM/ManyBody/Lattice/Lieb.lean

## Purpose
Lieb's theorem for the half-filled repulsive Hubbard model (K1, `SPEC.md` §7, statements approved by Miguel Marques on 2026-12-09).
- `lieb_hubbard`: site-dependent `U_x > 0`, `hubbardHamPH`. The ground space of `numSector (M + M) M` has `finrank = d + 1` and `S² = d(d+2)/4`, where `d = ||A| - |Aᶜ||`.
- `lieb_hubbard_const`: constant `U`, `hubbardHam`. It follows from the identity `H = H_PH + (U/2) N - MU/4` and a shift of the ground energy.
- Instances: `hubbardDimer_lieb` and `hubbardPath3_lieb`.
- Reusable pieces:
  - `lieb_assemble`: abstract, for any `H` commuting with `N↑`, `N↓`, `S⁺` and `S⁻` that has unique sector ground states with spin `S₀` on `[p, q]`, `p + q = M`.
  - `repulsive_sector`: the unique ground state of each sector `(a, M - a)`, through `phDn` and L1.
  - `spinSq_sector`.
  - `isGroundEnergyOn_shift` and `eigenspaceOn_shift`.
  - `spinZ_mul_spinMinus`, `commute_spinMinus_spinSq` and `spinZ_of_mem_upDnSector`.

## Decisions & Reasons
- The proof follows Lieb's footnote 6 (comparison) in every `S^z` sector, not the `U → ∞` limit. No Heisenberg or Marshall input is used.
- The spin of `ψ_a` comes from a nonzero overlap with the reference states of `LiebSpin` after `phDn`: their image is diagonal in `coeffMat`, with a common sign (`dnPhase_mul_soSign`).
- Energies on `[p, q]`: the ladder norms are `‖S⁺ψ_a‖² = (q-a)(a-p+1)‖ψ_a‖²` and `‖S⁻ψ_a‖² = (a-p)(q-a+1)‖ψ_a‖²`.
- Gaps outside `[p, q]` come from `eigen_gt_of_up_gt` and `eigen_gt_of_dn_gt` in `LiebAttractive`. These were generalised to unbalanced base sectors for this purpose.
- The case `|A| > |Aᶜ|` is reduced to the other case by swapping `A` and `Aᶜ`.

## Pitfalls
- Membership goals for `Module.End.mem_eigenspace_iff` carry a `toLinearMap` coercion. Use `change toFockCLM H _ = _` before rewriting with CLM lemmas.
- The statements are checked positionally in `tests/acceptance/HubbardLieb.lean`.
