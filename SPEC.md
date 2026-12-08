# SPEC — lean_dft#5: K1, Lieb's theorem on the Hubbard model (milestones 1, 2 and 3a)

Roadmap item **K1 ★** ([lattice plan](docs/proposals/lattice-models-2026-12.md), [roadmap](docs/ROADMAP.md),
section "lattice magnets"). Target (E. H. Lieb, PRL 62, 1201 (1989)): on a connected bipartite graph
`Λ = A ⊔ B` at half filling, the ground states of the repulsive Hubbard model have total spin
`S = ½||A| - |B||` and form one multiplet of dimension `2S + 1`.

This file fixes the definitions and theorem statements of this issue. Conventions are in
[`CONVENTIONS.md`](CONVENTIONS.md) §A, literature in [`REFERENCES.md`](REFERENCES.md) §A. The specification of
lean_dft#1 (Matsubara formalism) is in git history (commit `9353e61`); its acceptance tests
`tests/acceptance/Matsubara*.lean` stay as regression tests.

`docs/AGENTS.md` §4 asks for human approval of statements. Issue #5 asks for K1 and fixes its milestones;
the statements below are proposed with this merge request for Miguel's approval (the deviations D1–D3
in particular). The Builder proves them as written and does not change them (use `arena spec-ask` if one
looks wrong); the blueprint marks them `(statement pending approval)` until approved.

## 0. Scope of this issue and deviations from the draft statement

**This issue = milestones 1, 2 and 3a; the full K1 theorem is the next issue (§7).** Lieb's argument has
two parts of different size: uniqueness by spin-space reflection positivity, and the identification of
the spin. Together with the Fock-space model this is too large for one arena issue (estimated well over
2000 lines of Lean). This issue delivers

1. **the model** (§3): the Hubbard Hamiltonian with site-dependent `U` on the existing spin-½ Fock
   space (`QM/ManyBody/Spin.lean`), the spin operators `S^±, S^z, S²`, the sectors, conservation laws;
2. **Lieb's attractive theorem** (§4): for `U_x < 0` on any connected graph, uniqueness and positivity
   of the ground state in every sector `N↑ = N↓ = n`, and uniqueness with `S = 0` among all `2n`-electron
   states;
3. **(3a) the partial particle–hole transformation** (§5), which maps the repulsive half-filled model to
   an attractive one.

§7 records the full K1 statement, its sanity instances and the proof route for the next issue.

**Deviations from the draft in issue #5** (to be confirmed by Miguel on this merge request):

- **(D1) The draft K1 statement is false for site-dependent `U` in the `U_x n_{x↑} n_{x↓}` form.**
  Counterexample: the 4-cycle `0–1–2–3–0` (bipartite, `A = {0, 2}`), `t_xy = 1` on its four edges,
  `U = (1, 1, 20, 20)`, `N = 4`. Exact diagonalization of `Σ t c†c + Σ U_x n_{x↑} n_{x↓}` in the
  4-electron sector gives a threefold degenerate ground level `E₀ = -2.478808` with `S(S+1) = 2`
  (a triplet), below the lowest singlet `-2.437908` (gap `0.0409`); Lieb's value is `S = 0`. Random
  tests found further violations, e.g. on the star `K_{1,4}` a doublet `0.033` below the `S = 3/2`
  quartet. Lieb's theorem 2 assumes `U_x = U` constant; his remark (6) notes that particle–hole symmetry
  is required. The difference `Σ U_x n↑n↓ - Σ U_x (n↑ - ½)(n↓ - ½) = ½ Σ U_x (n↑ + n↓) - ¼ Σ U_x` is a
  site potential, constant on the `N`-electron sector only when `U` is constant. **Corrected statement
  (§7):** site-dependent `U_x > 0` in the particle–hole symmetric form `Σ_x U_x (n_{x↑} - ½)(n_{x↓} - ½)`
  (`hubbardHamPH`), plus the corollary for constant `U` in the `n↑n↓` form (Lieb's own statement). With
  the symmetric form the theorem passed every test (dimer, paths of 3–5 sites, 4-cycle, `K_{1,3}`,
  `K_{1,4}`, `K_{2,3}`, a 5-site tree; random `t` of both signs, `U_x ∈ [0.01, 100]`), including both
  counterexamples above.
- **(D2) `|Λ|` need not be even.** Lieb (and Tasaki's review, Thm 5.2) assume `|Λ|` even. The issue does
  not; the route of §7 works for every `|Λ|` (at half filling every sector `(N↑, N↓)` is mapped to a
  balanced attractive sector), and the numerical tests include `|Λ| = 3, 5`. Kept as in the issue.
- **(D3) Attractive theorem:** stated with an arbitrary real symmetric `t` (diagonal entries are site
  potentials, entries off the graph allowed) that is nonzero on the edges of a connected graph `G`, as in
  Lieb's theorem 1, plus a positivity statement (§4, L1) that the next issue needs.

## 1. Deliverables and layering

| Module | Namespace | Content |
|---|---|---|
| `QM/ManyBody/Lattice/Hubbard.lean` | `QM.ManyBody` | §2 definitions except `sublatticeSign`, `phDn`; §3 (H1–H5) |
| `QM/ManyBody/Lattice/LiebAttractive.lean` | `QM.ManyBody` | §4 (L1–L4) |
| `QM/ManyBody/Lattice/HubbardParticleHole.lean` | `QM.ManyBody` | `sublatticeSign`, `phDn`; §5 (P1–P4) |

- The acceptance tests import exactly these three modules. Further files (proof steps, e.g. the matrix
  analysis of §4) may be added in `QM/ManyBody/Lattice/`, namespace `QM.ManyBody`; a pure linear-algebra
  lemma may go to `ForMathlib` under its Mathlib namespace.
- Allowed imports: Mathlib, Physlib, `ForMathlib`, `QM/Finite`, `QM/ManyBody` (in particular
  `QM.ManyBody.Spin`, `QM.ManyBody.ParticleHole`, `QM.ManyBody.Configurations`,
  `QM.ManyBody.Lattice.SpinExchange`, `QM.ManyBody.Lattice.MarshallGround`). **Not** `DFT/…`
  (`DFT/Lattice/Spin/FockBridge.lean`, `DFT/Lattice/Bridge/Hubbard.lean` and
  `DFT/Lattice/Basic/SingleParticle.lean` are in the later library; reuse their ideas only) and not
  `QM/Green` (a later folder).
- Register the new modules in `QM.lean`; regenerate `docs/MODULES.md` (`python3 scripts/ci/gen_module_index.py`).
- Hygiene (`scripts/ci/check_hygiene.py --strict`): copyright header, module docstring
  `/-! # Title … ## Main results -/`, ≤ 1000 lines per file, no `sorry`/`axiom`/`native_decide`/
  `implemented_by`/`unsafe`, `maxHeartbeats` only with a `-- heartbeats: <reason>` comment. No `decide` on
  Fock-space matrices (the instances in L4 follow from the general theorems).
- `docs/LOCKS.md`: add a line for `QM/ManyBody/Lattice` while working, remove it at the end.
- Write `memory/<path>.md` for every new or edited file.

## 2. Definitions (copy verbatim)

The acceptance tests check these by `rfl` (`Iff.rfl` for the predicate). Plain `def`/`noncomputable def`
with exactly these bodies, no `irreducible_def`, no pattern matching. In namespace `QM.ManyBody` with
`open Matrix Finset` and `variable {M : ℕ}`.

```lean
/-- The Hubbard Hamiltonian `Σ_{xy,σ} t_xy c†_{xσ} c_{yσ} + Σ_x U_x n_{x↑} n_{x↓}`; real hoppings
(diagonal entries are site potentials), site-dependent `U`. -/
noncomputable def hubbardHam (t : Matrix (Fin M) (Fin M) ℝ) (U : Fin M → ℝ) : FockOp (M + M) :=
  spinOneBody (t.map ((↑) : ℝ → ℂ)) (t.map ((↑) : ℝ → ℂ)) +
    ∑ x, (U x : ℂ) • (num (upM x) * num (dnM x))

/-- The particle–hole symmetric form `Σ_{xy,σ} t_xy c†_{xσ} c_{yσ} + Σ_x U_x (n_{x↑} - ½)(n_{x↓} - ½)`. -/
noncomputable def hubbardHamPH (t : Matrix (Fin M) (Fin M) ℝ) (U : Fin M → ℝ) :
    FockOp (M + M) :=
  spinOneBody (t.map ((↑) : ℝ → ℂ)) (t.map ((↑) : ℝ → ℂ)) +
    ∑ x, (U x : ℂ) • ((num (upM x) - (2⁻¹ : ℂ) • 1) * (num (dnM x) - (2⁻¹ : ℂ) • 1))

/-- `N↑ = Σ_x n_{x↑}`. -/
noncomputable def numUp : FockOp (M + M) := ∑ x, num (upM x)

/-- `N↓ = Σ_x n_{x↓}`. -/
noncomputable def numDn : FockOp (M + M) := ∑ x, num (dnM x)

/-- `S⁺ = Σ_x c†_{x↑} c_{x↓}`. -/
noncomputable def spinPlus : FockOp (M + M) := ∑ x, cre (upM x) * ann (dnM x)

/-- `S⁻ = Σ_x c†_{x↓} c_{x↑}`. -/
noncomputable def spinMinus : FockOp (M + M) := ∑ x, cre (dnM x) * ann (upM x)

/-- `S^z = ½ (N↑ - N↓)`. -/
noncomputable def spinZ : FockOp (M + M) := (2⁻¹ : ℂ) • (numUp - numDn)

/-- `S² = ½ (S⁺S⁻ + S⁻S⁺) + (S^z)²`, with eigenvalues `S(S + 1)`. -/
noncomputable def spinSq : FockOp (M + M) :=
  (2⁻¹ : ℂ) • (spinPlus * spinMinus + spinMinus * spinPlus) + spinZ * spinZ

/-- The `N`-particle sector `N̂ Ψ = N Ψ` of `K` modes. -/
noncomputable def numSector (K N : ℕ) : Submodule ℂ (Fock K) :=
  Module.End.eigenspace (toFockCLM (numTot : FockOp K)).toLinearMap (N : ℂ)

/-- The sector `N↑ Ψ = a Ψ`, `N↓ Ψ = b Ψ`. -/
noncomputable def upDnSector (M a b : ℕ) : Submodule ℂ (Fock (M + M)) :=
  Module.End.eigenspace (toFockCLM (numUp : FockOp (M + M))).toLinearMap (a : ℂ) ⊓
    Module.End.eigenspace (toFockCLM (numDn : FockOp (M + M))).toLinearMap (b : ℂ)

/-- `E` is the ground energy of `H` on the subspace `S`: `⟨Φ, HΦ⟩ ≥ E ‖Φ‖²` on `S`, attained by an
eigenvector `HΨ = EΨ`, `0 ≠ Ψ ∈ S`. -/
def IsGroundEnergyOn {K : ℕ} (H : FockOp K) (S : Submodule ℂ (Fock K)) (E : ℝ) : Prop :=
  (∀ Φ ∈ S, E * ‖Φ‖ ^ 2 ≤ (inner ℂ Φ (toFockCLM H Φ)).re) ∧
    ∃ Ψ ∈ S, Ψ ≠ 0 ∧ toFockCLM H Ψ = (E : ℂ) • Ψ

/-- The eigenvectors of `H` in `S` with eigenvalue `E`; the ground space on `S` when `E` is the ground
energy. -/
noncomputable def eigenspaceOn {K : ℕ} (H : FockOp K) (S : Submodule ℂ (Fock K)) (E : ℝ) :
    Submodule ℂ (Fock K) :=
  S ⊓ Module.End.eigenspace (toFockCLM H).toLinearMap (E : ℂ)

/-- Lieb's coefficient matrix `W_{αβ} = Ψ(α↑ ∪ β↓)` on pairs of `n`-site configurations. -/
def coeffMat (n : ℕ) (Ψ : Fock (M + M)) : Matrix (Conf M n) (Conf M n) ℂ :=
  fun α β => Ψ (spinConf α.1 β.1)

/-- The sublattice sign `ε_A(x)`: `1` on `A`, `-1` off `A`. -/
def sublatticeSign (A : Finset (Fin M)) (x : Fin M) : ℂ := if x ∈ A then 1 else -1

/-- The partial particle–hole transformation of the spin-down electrons with sublattice sign:
`|u↑ ∪ v↓⟩ ↦ (Π_{x ∉ v} (-1)^x ε_A(x)) |u↑ ∪ vᶜ↓⟩`. -/
def phDn (A : Finset (Fin M)) : FockOp (M + M) := fun w' w =>
  if upPart w' = upPart w ∧ dnPart w' = (dnPart w)ᶜ then
    ∏ x ∈ dnPart w', (-1) ^ (x : ℕ) * sublatticeSign A x
  else 0
```

Remarks. `hubbardHam t (fun _ => U)` is the existing `spinOneBody … + hubbardOp U` (H2). `numSector` is
the subspace version of `IsNState` (`QM/ManyBody/RDM.lean`), without normalization; `eigenspaceOn` and
`IsGroundEnergyOn` are the subspace versions of the ground-state notions used in `QM/Green`. Since
`|spinConf α β⟩ = Π_{x∈α} c†_{x↑} Π_{y∈β} c†_{y↓} |0⟩` (increasing order, all up modes first), `coeffMat`
is Lieb's `W` with the same sign convention for both species. The sign in `phDn` makes
`c_{x↓} ↦ ε_A(x) c†_{x↓}` exactly (P2); it is `D ∘ P` on the spin-down factor, `P` the existing
`QM.ManyBody.ph` and `D |s⟩ = Π_{x∈s} (-1)^x ε_A(x) |s⟩`.

## 3. Milestone 1: the model (module `Hubbard`)

```lean
-- H1 Hermiticity
theorem hubbardHam_isHermitian {t : Matrix (Fin M) (Fin M) ℝ} (ht : t.IsSymm) (U : Fin M → ℝ) :
    (hubbardHam t U).IsHermitian
theorem hubbardHamPH_isHermitian {t : Matrix (Fin M) (Fin M) ℝ} (ht : t.IsSymm)
    (U : Fin M → ℝ) : (hubbardHamPH t U).IsHermitian

-- H2 the two forms of the interaction; the existing constant-U operator
theorem hubbardHam_const (t : Matrix (Fin M) (Fin M) ℝ) (U : ℝ) :
    hubbardHam t (fun _ => U) =
      spinOneBody (t.map ((↑) : ℝ → ℂ)) (t.map ((↑) : ℝ → ℂ)) + hubbardOp (U : ℂ)
theorem hubbardHamPH_eq (t : Matrix (Fin M) (Fin M) ℝ) (U : Fin M → ℝ) :
    hubbardHamPH t U =
      hubbardHam (t - diagonal fun x => U x / 2) U + (((∑ x, U x) / 4 : ℝ) : ℂ) • 1

-- H3 spin algebra
theorem numTot_eq_numUp_add_numDn : (numTot : FockOp (M + M)) = numUp + numDn
theorem spinZ_isHermitian : (spinZ : FockOp (M + M)).IsHermitian
theorem spinMinus_eq_conjTranspose : (spinMinus : FockOp (M + M)) = spinPlusᴴ
theorem spinPlus_mul_spinMinus_sub :
    spinPlus * spinMinus - spinMinus * spinPlus = (2 : ℂ) • (spinZ : FockOp (M + M))
theorem spinSq_eq :
    (spinSq : FockOp (M + M)) = spinMinus * spinPlus + spinZ * spinZ + spinZ

-- H4 conservation laws, for every real t (not necessarily symmetric) and every U
theorem hubbardHam_commute_numUp (t : Matrix (Fin M) (Fin M) ℝ) (U : Fin M → ℝ) :
    Commute (hubbardHam t U) numUp
theorem hubbardHam_commute_numDn (t : Matrix (Fin M) (Fin M) ℝ) (U : Fin M → ℝ) :
    Commute (hubbardHam t U) numDn
theorem hubbardHam_commute_spinPlus (t : Matrix (Fin M) (Fin M) ℝ) (U : Fin M → ℝ) :
    Commute (hubbardHam t U) spinPlus
theorem hubbardHam_commute_spinMinus (t : Matrix (Fin M) (Fin M) ℝ) (U : Fin M → ℝ) :
    Commute (hubbardHam t U) spinMinus
theorem hubbardHam_commute_spinSq (t : Matrix (Fin M) (Fin M) ℝ) (U : Fin M → ℝ) :
    Commute (hubbardHam t U) spinSq

-- H5 sectors as supports
theorem mem_numSector_iff {K N : ℕ} {Ψ : Fock K} :
    Ψ ∈ numSector K N ↔ ∀ s, Ψ s ≠ 0 → s.card = N
theorem mem_upDnSector_iff {a b : ℕ} {Ψ : Fock (M + M)} :
    Ψ ∈ upDnSector M a b ↔ ∀ w, Ψ w ≠ 0 → (upPart w).card = a ∧ (dnPart w).card = b
```

Mathematics. H2: `spinOneBody h h` contains `Σ_x h_xx (n_{x↑} + n_{x↓})`, so subtracting `diag(U/2)` from
`t` produces `-½ Σ U_x (n↑ + n↓)`, and `(n↑ - ½)(n↓ - ½) = n↑n↓ - ½(n↑ + n↓) + ¼`. H3: the canonical
anticommutation relations (`ann_mul_cre_add`, …) give `[c†_a c_b, c†_c c_d] = δ_bc c†_a c_d - δ_ad c†_c c_b`,
hence `[S⁺, S⁻] = Σ_x (n_{x↑} - n_{x↓})`; `S² = S⁻S⁺ + (S^z)² + S^z` follows. H4: the hopping is
spin-independent (the same matrix for both species), so it commutes with every `Σ_x c†_{xσ} c_{xσ'}`;
`n_{x↑} n_{x↓}` commutes with `c†_{x↑} c_{x↓}` (both products vanish unless exactly one spin is at `x`).
No hypothesis on `t` is needed (checked numerically for non-symmetric `t`). H5: `numTot_mulVec` and the
analogous formula `(N↑ v)(w) = |upPart w| v(w)`.

Proof hints. Reuse `spinOneBody_mulVec_tens`, `hop_upM_mulVec_tens`, `hop_dnM_mulVec_tens`,
`hubbardOp_mulVec` (generalize to site-dependent `U`), `num_isHermitian`, `ext_of_mulVec`. The product-vector
calculus (`tens`, `funext_spin`) avoids most Jordan–Wigner bookkeeping.

## 4. Milestone 2: Lieb's attractive theorem (module `LiebAttractive`)

Hypotheses common to L1–L3, in this order (`open scoped ComplexOrder` for `PosDef`):

```lean
{t : Matrix (Fin M) (Fin M) ℝ} (ht : t.IsSymm)
{G : SimpleGraph (Fin M)} (hG : G.Connected) (hGt : ∀ x y, G.Adj x y → t x y ≠ 0)
{U : Fin M → ℝ} (hU : ∀ x, U x < 0) {n : ℕ} (hn : n ≤ M)
```

```lean
-- L1 positivity (spin-space reflection positivity + Perron–Frobenius)
theorem hubbard_attractive_posDef <hypotheses> :
    ∃ (E : ℝ) (Ψ : Fock (M + M)), IsGroundEnergyOn (hubbardHam t U) (upDnSector M n n) E ∧
      eigenspaceOn (hubbardHam t U) (upDnSector M n n) E = Submodule.span ℂ {Ψ} ∧
      (coeffMat n Ψ).PosDef

-- L2 uniqueness in the sector N↑ = N↓ = n
theorem hubbard_attractive_unique_upDnSector <hypotheses> :
    ∃ E : ℝ, IsGroundEnergyOn (hubbardHam t U) (upDnSector M n n) E ∧
      Module.finrank ℂ (eigenspaceOn (hubbardHam t U) (upDnSector M n n) E) = 1

-- L3 Lieb's theorem 1(b): uniqueness among all 2n-electron states, and S = 0
theorem hubbard_attractive_unique <hypotheses> :
    ∃ E : ℝ, IsGroundEnergyOn (hubbardHam t U) (numSector (M + M) (2 * n)) E ∧
      Module.finrank ℂ (eigenspaceOn (hubbardHam t U) (numSector (M + M) (2 * n)) E) = 1 ∧
      ∀ Ψ ∈ eigenspaceOn (hubbardHam t U) (numSector (M + M) (2 * n)) E,
        toFockCLM spinSq Ψ = 0

-- L4 instances (proved from L3, not by computation)
theorem hubbardDimer_attractive :
    ∃ E : ℝ, IsGroundEnergyOn (hubbardHam !![0, -1; -1, 0] fun _ => -4) (numSector (2 + 2) 2) E ∧
      Module.finrank ℂ
        (eigenspaceOn (hubbardHam !![0, -1; -1, 0] fun _ => -4) (numSector (2 + 2) 2) E) = 1 ∧
      ∀ Ψ ∈ eigenspaceOn (hubbardHam !![0, -1; -1, 0] fun _ => -4) (numSector (2 + 2) 2) E,
        toFockCLM spinSq Ψ = 0
theorem hubbardPath3_attractive {n : ℕ} (hn : n ≤ 3) :
    ∃ E : ℝ, IsGroundEnergyOn (hubbardHam !![0, -1, 0; -1, 0, -1; 0, -1, 0] ![-1, -2, -3])
        (numSector (3 + 3) (2 * n)) E ∧
      Module.finrank ℂ (eigenspaceOn (hubbardHam !![0, -1, 0; -1, 0, -1; 0, -1, 0] ![-1, -2, -3])
        (numSector (3 + 3) (2 * n)) E) = 1 ∧
      ∀ Ψ ∈ eigenspaceOn (hubbardHam !![0, -1, 0; -1, 0, -1; 0, -1, 0] ![-1, -2, -3])
        (numSector (3 + 3) (2 * n)) E, toFockCLM spinSq Ψ = 0
```

The explicit arguments of L1–L3 are `ht hG hGt hU hn`. For L4 use `G = SimpleGraph.pathGraph 2` resp.
`pathGraph 3` (`connected_pathGraph_add_one`, `pathGraph_adj`). Reference values (exact diagonalization,
not part of the statements): dimer `E₀ = -2 - 2√2 = -4.828427`, gap `0.828427`; path, `n = 0, 1, 2, 3`:
`E₀ = 0, -4, -6.199340, -6`, all nondegenerate with `S = 0`.

Mathematics (Lieb 1989, proof of theorem 1, in this basis). Let `K : Matrix (Conf M n) (Conf M n) ℝ` be
the `n`-particle matrix of `Σ t_xy c†_x c_y` (`K_{αβ} = oneBody (t.map ofReal) α β`, real symmetric; diagonal
`Σ_{x∈α} t_xx`, off-diagonal `± t_xy` for one hop) and `L_x = diagonal (occF x)`.

1. *Sector form.* For `Ψ ∈ upDnSector M n n` with `W = coeffMat n Ψ`, `coeffMat n (HΨ) = K W + W K +
   Σ_x U_x L_x W L_x` (the down factor acts as `W Kᵀ = W K`; the parities in `cre_dnM_mulVec_tens` cancel
   in hopping terms). The sector is isometric to `Matrix (Conf M n) (Conf M n) ℂ` with the Frobenius norm.
2. *Hermitian reduction.* `W ↦ Wᴴ` preserves the eigenspace (all matrices real symmetric), so the complex
   eigenspace is spanned by Hermitian `W`. For Hermitian `W`, `⟨Ψ, HΨ⟩ = 2 Tr(K W²) + Σ U_x Tr(W L_x W L_x)`.
3. *Reflection positivity.* With `|W|` the matrix absolute value (continuous functional calculus),
   `|W|² = W²` and, in an eigenbasis of `W`, `Tr(W L W L) = Σ_{ij} w_i w_j |L_ij|² ≤ Tr(|W| L |W| L)`.
   For `U_x < 0`: `E(|W|) ≤ E(W)`, so `|W|` is again a ground state.
4. *Perron–Frobenius.* If `R ≥ 0` satisfies `K R + R K + Σ U_x L_x R L_x = E R` and `RV = 0`, the expectation
   in `V` gives `Σ U_x ⟨L_x V, R L_x V⟩ = 0`, hence `R L_x V = 0` (all `U_x < 0`), and then `R K V = 0`. So
   `ker R` is invariant under every `L_x` and under `K`. The products of the `L_x` contain the coordinate
   projections `e_α e_αᵀ = Π_{x∈α} L_x` (on `n`-subsets), and `K_{βα} = ± t_xy ≠ 0` when `β = α - y + x`
   along an edge; edge moves connect all `n`-subsets (`spinExchange_induction` in
   `QM/ManyBody/Lattice/SpinExchange.lean`, `SpinSector V r = Set.powersetCard V r`). Hence `ker R = 0` or
   everything: a positive semidefinite ground state is positive definite or zero. Applied to `|W| ± W`:
   `W = ±|W|`. Two independent Hermitian ground states `W₁ > 0`, `W₂` give a nonzero singular
   `W₁ + d W₂ ≥ 0` at the boundary of `{d : W₁ + d W₂ > 0}`, a contradiction. This gives L1 and L2.
5. *All `2n`-electron states (L3).* By H4 and H3, `S⁻` maps the eigenspace at `E` in sector `(n+m, n-m)` to
   sector `(n+m-1, n-m+1)`, injectively for `m ≥ 1` since `‖S⁻φ‖² = ‖S⁺φ‖² + 2m‖φ‖²`; so every energy of a
   sector `m ≠ 0` occurs in sector `0`. `S = 0`: by L1, `W_αα > 0`, so `Ψ` overlaps the state
   `|α↑ ∪ α↓⟩` (every site doubly occupied or empty), which has `S² = 0`; since `S²` maps the
   one-dimensional ground space of the `(n, n)` sector into itself (H4), `S² Ψ = 0`, hence `S^± Ψ = 0`, and
   then `‖S⁻φ‖² ≥ 2‖φ‖²` excludes ground states in the sectors `m = ±1` and beyond.

Proof hints. `QM.ManyBody.Marshall.real_ground_data` (lowest eigenvalue and a real eigenvector of a real
symmetric matrix on a configuration type, with the variational bound) applies to the sector matrix on
`Conf M n × Conf M n`. `ForMathlib/Analysis/Matrix/HermitianCFC.lean` has spectral helpers for Hermitian
matrices; `QM.ManyBody.occF` is the occupation. `Matrix.PosDef.diag_pos` gives `W_αα > 0`.

Numerical check: 480 random cases (connected graphs on 2–4 sites including non-bipartite ones, random
site potentials and off-graph entries, `U_x ∈ -[0.01, 30]`, every `n`): the `(n, n)` and `2n` ground
states are nondegenerate (smallest gap `0.145`), the `2n` ground state has `S² = 0`, and `W` is positive
definite after fixing the sign (`W → φφᵀ`, a Slater product of rank one, as `U → 0`).

## 5. Milestone 3a: the partial particle–hole transformation (module `HubbardParticleHole`)

```lean
-- P1 unitarity, action on basis vectors
theorem phDn_mul_conjTranspose (A : Finset (Fin M)) : phDn A * (phDn A)ᴴ = 1
theorem phDn_mulVec_single (A : Finset (Fin M)) (u v : Finset (Fin M)) :
    phDn A *ᵥ Pi.single (spinConf u v) 1 =
      (∏ x ∈ vᶜ, (-1) ^ (x : ℕ) * sublatticeSign A x) • Pi.single (spinConf u vᶜ) 1

-- P2 operator transforms
theorem phDn_ann_upM (A : Finset (Fin M)) (x : Fin M) :
    phDn A * ann (upM x) * (phDn A)ᴴ = ann (upM x)
theorem phDn_ann_dnM (A : Finset (Fin M)) (x : Fin M) :
    phDn A * ann (dnM x) * (phDn A)ᴴ = sublatticeSign A x • cre (dnM x)
theorem phDn_numUp (A : Finset (Fin M)) : phDn A * numUp * (phDn A)ᴴ = numUp
theorem phDn_numDn (A : Finset (Fin M)) : phDn A * numDn * (phDn A)ᴴ = (M : ℂ) • 1 - numDn
theorem phDn_spinPlus (A : Finset (Fin M)) :
    phDn A * spinPlus * (phDn A)ᴴ = ∑ x, sublatticeSign A x • (cre (upM x) * cre (dnM x))

-- P3 the Hubbard Hamiltonian: repulsive ↦ attractive
theorem phDn_spinOneBody (A : Finset (Fin M)) {t : Matrix (Fin M) (Fin M) ℝ} (ht : t.IsSymm)
    (hbip : ∀ x y, t x y ≠ 0 → (x ∈ A ↔ y ∉ A)) :
    phDn A * spinOneBody (t.map ((↑) : ℝ → ℂ)) (t.map ((↑) : ℝ → ℂ)) * (phDn A)ᴴ =
      spinOneBody (t.map ((↑) : ℝ → ℂ)) (t.map ((↑) : ℝ → ℂ))
theorem phDn_hubbardHamPH (A : Finset (Fin M)) {t : Matrix (Fin M) (Fin M) ℝ} (ht : t.IsSymm)
    (hbip : ∀ x y, t x y ≠ 0 → (x ∈ A ↔ y ∉ A)) (U : Fin M → ℝ) :
    phDn A * hubbardHamPH t U * (phDn A)ᴴ = hubbardHamPH t (-U)

-- P4 sectors: (a, b) ↦ (a, M - b)
theorem phDn_mem_upDnSector_iff (A : Finset (Fin M)) {a b : ℕ} (hb : b ≤ M)
    {Ψ : Fock (M + M)} :
    toFockCLM (phDn A) Ψ ∈ upDnSector M a (M - b) ↔ Ψ ∈ upDnSector M a b
```

`hbip` says that `t` only connects `A` with its complement; it forces `t_xx = 0` (no site potentials).

Mathematics. On product vectors `phDn A (f ⊗ g) = f ⊗ (D P g)` (`tens`, `QM/ManyBody/Spin.lean`), `P = ph`
(`QM/ManyBody/ParticleHole.lean`), so up-mode operators are untouched, and by `ph_ann_ph`
(`P c_x P = (-1)^x c_x†`) and `D c_x† D = (-1)^x ε_A(x) c_x†` one gets `c_{x↓} ↦ ε_A(x) c†_{x↓}`. Hence
`n_{x↓} ↦ 1 - n_{x↓}`, `c†_{x↓} c_{y↓} ↦ ε_A(x) ε_A(y) (δ_xy - c†_{y↓} c_{x↓})`, and for bipartite symmetric `t`
(`ε_A(x) ε_A(y) = -1` whenever `t_xy ≠ 0`, `t_xx = 0`) the down hopping is invariant;
`(n↑ - ½)(n↓ - ½) ↦ -(n↑ - ½)(n↓ - ½)`. In the `n↑n↓` form one gets
`Φ hubbardHam t U Φ† = hubbardHam t (-U) + Σ U_x n_{x↑}`: the extra up-spin potential is why that form
needs constant `U` (D1). By `hubbardHamPH_eq`, `hubbardHamPH t (-U)` is `hubbardHam` with hopping
`t + diag(U/2)` and interaction `-U`, plus a constant: an attractive model to which L1–L2 apply. All
P-statements were checked numerically with the repository's Jordan–Wigner convention for `M = 2, 3, 4`
and random `A`.

## 6. Acceptance tests, held-out tests and project checks

| File | Checks |
|---|---|
| `tests/acceptance/HubbardModel.lean` | the definitions of §2 in `Hubbard` (`rfl`), H1, H2, H5 |
| `tests/acceptance/HubbardSpin.lean` | the spin definitions (`rfl`), H3, H4 |
| `tests/acceptance/HubbardLiebAttractive.lean` | L1–L4 |
| `tests/acceptance/HubbardParticleHole.lean` | `sublatticeSign`, `phDn` (`rfl`), P1 (unitarity), P2, P3, P4 |
| `tests/acceptance/CHECKS` | hygiene (`--strict`), layering, module index, main results ⊂ blueprint |

Each item is `example <binders> : <statement> := name <explicit args>`, so the name, the statement (up to
definitional unfolding) and the order of explicit arguments are fixed. Copy the statements of §3–§5
literally. Held-out tests (not in the repository) use only the names and statements of this file,
including `phDn_mulVec_single`, which has no visible test. All acceptance and held-out files were
type-checked against a mock (§2 verbatim, theorems `sorry`) on main `6ecf21d` (Lean 4.36.0, Mathlib
through Physlib).

## 7. The next issue: the full K1 statement (recorded, not part of this issue)

Same namespace, module `QM/ManyBody/Lattice/Lieb.lean`. Statements (type-checked against the mock):

```lean
-- K1 (site-dependent U, particle–hole symmetric form; any |Λ|)
theorem lieb_hubbard {t : Matrix (Fin M) (Fin M) ℝ} (ht : t.IsSymm)
    {G : SimpleGraph (Fin M)} (hG : G.Connected) (htG : ∀ x y, t x y ≠ 0 ↔ G.Adj x y)
    (A : Finset (Fin M)) (hA : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A))
    {U : Fin M → ℝ} (hU : ∀ x, 0 < U x) :
    ∃ E : ℝ, IsGroundEnergyOn (hubbardHamPH t U) (numSector (M + M) M) E ∧
      Module.finrank ℂ (eigenspaceOn (hubbardHamPH t U) (numSector (M + M) M) E) =
        ((A.card : ℤ) - (Aᶜ.card : ℤ)).natAbs + 1 ∧
      ∀ Ψ ∈ eigenspaceOn (hubbardHamPH t U) (numSector (M + M) M) E,
        toFockCLM spinSq Ψ =
          ((((A.card : ℤ) - (Aᶜ.card : ℤ)).natAbs * (((A.card : ℤ) - (Aᶜ.card : ℤ)).natAbs + 2) / 4 :
            ℝ) : ℂ) • Ψ

-- Lieb's own statement: constant U in the n↑n↓ form, same conclusion
theorem lieb_hubbard_const … {U : ℝ} (hU : 0 < U) : … (hubbardHam t fun _ => U) …

-- instances: the dimer (S = 0, nondegenerate) and the 3-site path, A = {1} (S = ½, a doublet)
theorem hubbardDimer_lieb :      -- hubbardHamPH !![0, -1; -1, 0] (fun _ => 4), numSector (2 + 2) 2:
                                 -- finrank = 1, S² Ψ = 0
theorem hubbardPath3_lieb :      -- hubbardHamPH !![0, -1, 0; -1, 0, -1; 0, -1, 0] ![1, 2, 3],
                                 -- numSector (3 + 3) 3: finrank = 2, S² Ψ = ((3/4 : ℝ) : ℂ) • Ψ
```

`2S = d := ||A| - |B||`, `S(S + 1) = d(d + 2)/4`. Reference values: dimer `E₀ = -2.828427` (gap `0.828`);
path `E₀ = -3.351025` (doublet, gap `1.127`).

Proof route (the Spec's plan; every step checked numerically on the graphs listed in D1). Take
`|A| ≤ |B|` (else swap), `S₀ = (|B| - |A|)/2`.

1. *Uniqueness in every half-filled sector.* `phDn A` maps `(a, M - a)` to `(a, a)` (P4) and `hubbardHamPH t U`
   to `hubbardHamPH t (-U)` (P3), which by `hubbardHamPH_eq` is an attractive `hubbardHam` with hopping
   `t + diag(U/2)` plus a constant. L1 gives a unique ground state `ψ_a` of each sector `(a, M - a)`, with
   `coeffMat a (phDn A ψ_a)` positive definite for a suitable normalization.
2. *Reference states.* Fix an injection `π : A → B`; let `R = B \ π(A)`, `|R| = 2S₀`. The state
   `Φ_ref = Π_{x∈A} (c†_{x↑} c†_{π(x)↓} - c†_{x↓} c†_{π(x)↑}) Π_{r∈R} c†_{r↑} |0⟩` has `N = M`, `S^z = S₀`,
   `S⁺ Φ_ref = 0`, so `S² = S₀(S₀ + 1)`. Every configuration in `(S⁻)^k Φ_ref` (`0 ≤ k ≤ 2S₀`) has each site
   singly occupied, so `phDn A` maps it onto the diagonal `α = β` of `coeffMat`; all its nonzero diagonal
   entries have one sign (this is where `ε_A` enters; checked for every injection on all test graphs).
3. *Spin of `ψ_a`.* For `|a - M/2| ≤ S₀`: `⟨(S⁻)^k Φ_ref, ψ_a⟩ = Σ_α W^ref_αα W_αα ≠ 0` (`W > 0` has positive
   diagonal), and `ψ_a`, the unique ground state of an `S²`-invariant sector, is an `S²` eigenvector; so
   `S(ψ_a) = S₀`. For `|a - M/2| > S₀`, `E_a > E_{S₀}`, else the sector `S^z = S₀` would contain two
   independent ground states (`ψ_{S₀}` and a lowered member of the multiplet of `ψ_a`, whose `S ≠ S₀`).
4. *Count.* The ground space of `numSector (M + M) M` is the direct sum over `|m| ≤ S₀` of one-dimensional
   sector ground spaces, all with `S = S₀`: dimension `2S₀ + 1`.

This avoids Lieb's `U → ∞` limit (perturbation theory and the Heisenberg Lieb–Mattis theorem); it is the
comparison argument of Lieb's footnote 6, made in every `S^z` sector. The K3 Marshall results are not needed.

## 8. Documentation duties (Builder)

- Blueprint: a section "Lieb's theorem for the Hubbard model" in `blueprint/src/chapters/qm_many_body.tex`
  after "Bipartite spin systems", with `\lean{…}` for the definitions of §2 and for L1, L2, L3, P3, P4.
- `docs/MAIN_RESULTS.md`: add `QM.ManyBody.hubbard_attractive_unique` and `QM.ManyBody.phDn_hubbardHamPH`
  (both must be in the blueprint; CHECKS enforces it).
- `docs/ROADMAP.md`: K1 status 🟡 with a pointer to the modules; `docs/proposals/lattice-models-2026-12.md`:
  status line; `docs/formalization-log.md`: one dated line.
- `memory/<path>.md` for every new or edited file.

## 9. Out of scope

Lieb's theorem 1(a) (`U_x ≤ 0`, existence of an `S = 0` ground state without connectivity); the extended
models of Lieb's remark (2); Lieb–Mattis level ordering `E(S) < E(S + 1)`; the Heisenberg (`U → ∞`) limit;
η-pairing/SO(4) beyond P2; the full K1 statement (§7, next issue).
