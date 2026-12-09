# memory: QM/ManyBody/Lattice/LiebSpin.lean

## Purpose
The sign-free spin model on singly occupied configurations and the reference states of Lieb's theorem (K1, `SPEC.md` §7 step 2).
- `soEmb g`: embeds `g : Finset (Fin M) → ℂ` (up set `u`) as the Fock vector with value `soSign u * g u` on `spinConf u uᶜ`; `soSign u = (-1)^(Σ_{y∈u} y + C(|u|,2))` absorbs the Jordan–Wigner signs.
- `spinMinus_soEmb`/`spinPlus_soEmb`: on these states `S⁻`, `S⁺` act without signs, as `lowerOp g u = Σ_{x∉u} g (insert x u)` and `raiseOp g u = Σ_{x∈u} g (u.erase x)`.
- `refVec A π k`: for an injection `π : A → Aᶜ`, the coefficients of `(S⁻)^k Φ_ref` up to a positive factor (singlet pairs `{x, π x}`, up spins on `refRest A π = (A ∪ π A)ᶜ`). Key facts: `lowerOp_refVec` (`= -(k+1) • refVec (k+1)`), `raiseOp_refVec_zero`, `card_add_of_refVec_ne_zero`, `exists_refVec_ne_zero`.

## Decisions & Reasons
- Works with functions on up-sets rather than Fock vectors so that the ladder actions are plain sums, with no fermionic signs.
- `π` is a total function `Fin M → Fin M` with hypotheses `hπA`, `hπinj` on `A`, avoiding subtypes.

## Pitfalls
- Reuses `below_add_below_compl` from `QM/ManyBody/ParticleHole.lean`; redefining it breaks imports (duplicate simp lemma).
