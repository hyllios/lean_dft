# Consolidation proposals (2026-11-28) — statements for approval

Cleanup of duplicated developments. Per `AGENTS.md` §4 (and Miguel's confirmation that this covers internal helpers),
**every new or changed statement below needs approval before it is proved.** Nothing here has been implemented or
compiled; signatures are proposals. Approve per item (e.g. "UCP A1–A3 yes, B1 no").

## Overview

| Cluster | Section | Lines saved (est.) | Blueprint statements changed |
|---|---|---|---|
| Unique continuation (Line/UCP, HK, MeasurePotential/N{Ucp,Fer}, Neumann/{Chain,Half,Ucp,Fer,Young}) | [I](#i-unique-continuation) | ≈ 1000 (Tier A) + ≈ 470 (Tier B) | none in Tier A; Tier B flags B1–B3 |
| State spaces, ground states, positivity, meagre/dense | [II](#ii-state-spaces-ground-states-positivity-meagredense) | ≈ 1400 | none required; optional items flagged |
| Pair density / interacting HK (MeasurePotential/{Pair,HKgen,HKend,NHKc}, Neumann/HK{a,b,c}) | [III](#iii-pair-density-and-interacting-hk) | ≈ 400 | none required; §5 optional |
| Lattice, Picone, small items | [IV](#iv-lattice-picone-and-small-items) | ≈ 500 | none |
| **Total** | | **≈ 3300 (+ ≈ 470 with Tier B)** | |

All blueprint (`\lean{}`) and `MAIN_RESULTS` declarations keep their statements in the default plan; they only get
new proofs. Changes to such statements are listed separately in each section and need explicit sign-off.

## Reconciliation across sections

- **One weak-derivative interface.** Sections I (A1) and II (2.5) both propose a weak derivative parametrised by the
  test class. Use **I-A1** (`TestFam` structure + `IsWDT`, file `Line/H1/Test.lean`); II-2.5's `isWDT_tens`,
  `int_rhoN_of_sym` are restated over `TestFam`.
- **`boxI` vs `Sine.box`** (II-2.9) and the `boxI` kinetic lemmas (III-2.6): do the `box` merge first, then III-2.6
  is stated on the surviving name.
- **`rsgn`**: II-2.9 suggests Mathlib's `Real.sign`; I-B3 suggests keeping `Sobolev.sgn` (ForMathlib). Recommendation:
  `Real.sign` (it exists upstream), with the scalar smoothing lemmas moved to ForMathlib (I-B3). Needs blueprint edits.
- **Layering fact** (found by II and III): `Line/Neumann` already imports `Line/MeasurePotential` (5 files);
  `check_layers.py` only forbids cycles. Shared code can therefore live in MeasurePotential, though the proposals mostly
  put it lower (Line/H1, ForMathlib), which stays valid if that edge is ever cut.

## Approval log

| Date | Item | Decision (Miguel) |
|---|---|---|
| 2026-11-28 | IV: M1 Picone, M2 path sums (incl. M2b), M3 square wall, small moves (M5, M6, M8, M10) | approved; done |
| 2026-11-28 | IV: M7 (Prop. 9 restatement), M4/M9 new helpers, HubbardCertificates generator | not answered; left as is |
| 2026-11-28 | II-2.9 duplicate definitions: tentR→tentF, prodB→prodS, piM→productVolume, boxI→Sine.box, rsgn/Sobolev.sgn→Real.sign | approved; done |
| 2026-11-28 | III-4 file renames | approved; done |
| 2026-11-28 | I-A1 `TestFam`/`IsWDT` (statements as in §I-A1) | approved |
| 2026-11-28 | I Tier B: B1 (IsWD/IsWDN/dW/dWN as instances), B2 (weaken `LogData.mem`) | approved |
| 2026-11-28 | I Tier A: A2–A10 (statements as in §I) | approved |
| 2026-11-28 | II: 2.1–2.7 and the optional `Cond`/`Bset`/`BsetL`/`BsetH` as abbreviations of `D2Set` | approved |
| 2026-11-28 | "Accept all consolidation proposals from here on": III §2.1–2.8 and §5 (delete `hP`/rewrite `rX`, general `integral_abs_mul_le`, `SH_mul_le` constant); IV M4, M7, M9, HubbardCertificates generator | approved |
| 2026-11-28 | I: A1–A10, B1 (without F13) | done (a6d019c..ed58edb) |
| 2026-11-28 | I-B2 as approved is unprovable (`translate_lintegral_le` needs tests on all of ℝᴺ). Fix (a): field `cpt : IsCompact P` in `LogData`, new lemma: C¹ cutoff ζ (=1 near P, supp in cube) maps `IsWDT (TestFam.loc n)` to `IsWD`; `zero_set_translate`/`grad_L1_bound` use ζ·u; Neumann `zetaA` reuses it | approved |
| 2026-11-28 | I-B1 F13: draft (a) H1T/DomTS/kinT and (b) chamber lemmas over 𝒯, last section of this document | approved |
| 2026-11-28 | I-B2 and II 2.1–2.7 + D2Set abbreviations | done (28cf082..2485311); 2.4 `false_of_split` and 2.5 `isWDT_tens` skipped (see next rows) |
| 2026-11-28 | II-2.4 `false_of_split`: add `(hΨ0 : 0 < ∫ x, Ψ x ^ 2 ∂μN n)` (false without it) | approved |
| 2026-11-28 | II-2.5 `isWDT_tens`: move `H1N` (and basic API) from Neumann down to H1, state with `H1N` | approved |
| 2026-11-28 | B2 follow-up: delete `zetaA`, `Va`, `IsWDN.mul_cutoff`; `logData_H`/`logData_fer` build LogData from u instead of ζ·u | approved |
| 2026-11-28 | B2 helpers `dWT_spec`, `dWT_ae_eq`, `LogData.of_H1W` | approved |
| 2026-11-28 | II follow-ups (`false_of_split` with hΨ0, `H1N` → H1/WeakRep + `isWDT_tens`, cutoff code deleted) | done (f0db09b..c366873) |
| 2026-11-28 | `isWDN_tens` [BP]: drop the unused hypothesis `_hfc : ∀ j, Continuous (f j)` | approved; queued after F13 |
| 2026-11-28 | F13a, F13b partial | done (325138c..ed766f5); PhiY_memT, h1T_PhiBY, isWDT_PhiBY, kinT_PhiY_le skipped (need chain rule for |·| over 𝒯) |
| 2026-11-28 | F13b fix: `TestFam.HasChain 𝒯` (chain rule ∂(G∘Φ)=G'(Φ)∂Φ for C¹ G, |G'|≤L, G 0=0, Φ ∈ H1T 𝒯) with `hasChain_all` (from isWD_comp), `hasChain_face` (from isWDN_comp), `HasChain.abs` (via IsWDT.abs); the four skipped lemmas take `h𝒯 : 𝒯.HasChain` | approved (Miguel chose full chain rule over abs-only) |
| 2026-11-28 | F13b tidy: delete one-line Dirichlet helpers ae_abs_pmY, ae_abs_dW_pmY, ae_abs_DuY_pm, ae_dW_pm_symY, sum_phiY, isWD_RY_of_bound; keep `DphiYT` | approved |
| 2026-11-28 | F13 complete incl. HasChain, tidy, `isWDN_tens` | done (280d0b9..0963b2c) |
| 2026-11-28 | F13 leftovers: delete `DphiY`, `memLp_uY`, `h1W_RY`; add public `isWDT_PhiY` (𝒯.HasChain, hΨ, hR) so `sum_PhiY`/`sum_PhiYN` become instances and `memLp_uYN`, `isWDN_uY` go. Keep `hgc` in `kinN_prodS` | approved (1: no) |
| 2026-11-29 | F13 leftovers + III §2.1, §2.2, §2.4 | done (1fa2e12..e3f2dca) |
| 2026-11-29 | III §2.3, §2.5–§2.8 | done (1d6e381..afc7833) |
| 2026-11-29 | Drop unused `hζ` from `sum_integral_sq_mul_le` and `ha` from `integral_mul_eq_zero_of_sum_ae_zero` | approved |
| 2026-11-29 | Move `tendsto_abs_sq_of_L2` to WeakNec, `tendsto_abs_sq_trunc` as corollary | declined |
| 2026-11-29 | III §5.1–§5.3 + unused hyps | done (54dfe42..d146d38) |
| 2026-11-29 | New `memLp_cube'` (continuous ⇒ L² on `Cube' n`) replacing five local `have`s; shared SH/SHN arithmetic declined | approved (1 only) |
| 2026-11-29 | `memLp_cube'`, IV M4, M7, M9, HubbardCertificates generator | done (ef67ef2..75693b9); consolidation proposal complete |

## Decisions needed from Miguel

1. Approve/reject each proposal (sections I–IV).
2. Tier B of section I (redefine `IsWD`/`IsWDN`/`dW`/`dWN` as instances of `IsWDT`; weaken `LogData.mem`; `rsgn`).
3. Section IV-M7: delete `library_statement_from_general` + `prop9_library_case` (verbatim restatement of
   `ft_theorem2_counterexample`; both in the blueprint)? I had assumed the restatement is deliberate.
4. File renames (III-4): MeasurePotential `HKgen`→`PairLimit`, `HKend`→`InteractingHK`, `NHKc`→`ContinuousHK`;
   Neumann `HKa`→`SizeBounds`, `HKb`→`PairSmooth`, `HKc`→`HK`.
5. Exact-duplicate definitions (II-2.9): `tentR`→`tentF`, `prodB`→`prodS`, `piM`→`UnitCube.productVolume`,
   `boxI`→`Sine.box`, `rsgn` (see above). These delete names referenced in the blueprint.

## Order of work (one concern per commit, `AGENTS.md` §7)

1. Moves without statement changes (IV, parts of II/III).
2. New generic lemmas (approved statements), each with its first user.
3. Re-proofs of existing declarations as instances.
4. Deletions of superseded copies; blueprint `\lean{}` updates.
5. Renames.

---

# I. Unique continuation


Status: proposal only. Every new declaration below needs statement approval. No statement
of an existing declaration changes in Tier A; Tier B (end) lists changes that would.
Paths are relative to `DFT/Continuum/Line/`. Line counts are the current proof lengths.

#### 0. What the three developments actually differ in

* `IsWD k Φ G` (H1/Weak:66) and `IsWDN k Φ G` (Neumann/Weak:36) have **the same body**; only the
  test class differs: `ContDiff ℝ 1 φ` versus `TestN k φ` (C¹ and zero on the faces `x_k ∈ {0,1}`).
  Every duplicated proof below is the same text with `hφ` ↦ `hφ.1`, `dW` ↦ `dWN`,
  `trunc` ↦ `truncC`. The proofs use only four properties of the test class: its members are C¹;
  it is closed under multiplication by a C¹ function; it is closed under relabelling (`k ↦ σ⁻¹ k`);
  it contains `C¹_c(Cube)`.
* The potential (continuous / measure / H⁻¹) enters only in **one number**: the lower bound `-K`
  on `Σₖ ∫ ∂ₖu ∂ₖφ` for Moser's test function `φ = logTest η u ε`. The existing core lemmas
  `log_estimate_core` (MeasurePotential/NUcp:33) and `log_estimate_coreN` (Neumann/Ucp:166)
  **already have this form** (`hlow : -K ≤ Σ ∫ dW u · dW φ`). They differ only in `dW`/`dWN` and
  in `hηw` (η vanishing on the walls), which is needed only to make `logTest` an admissible
  variation in `H¹₀`. The algebra itself is independent of boundary conditions.
* The boundary matters at the end in only two places: (a) whether `logTest η u ε` is admissible in
  the Euler–Lagrange equation; (b) `LogData.mem : H1W u` (UCP/ZeroSet:244) is Dirichlet, which is
  why Neumann multiplies by the cutoff `zetaA` (Neumann/Ucp:71) before building `LogData`.

So the abstraction is: (i) a **test-class parameter** for the weak-derivative lemmas, and (ii) the
log estimate stated for an **explicit derivative vector `D`**, with no weak derivative at all.

#### 1. Duplicated families

Legend: **=** identical up to renaming; **⊂** special case (left is more special);
**~** analogous (same skeleton, different inputs).

| # | Family | Declarations (file:line, proof lines) | Relation |
|---|---|---|---|
| F1 | Chain rule via truncations | `isWD_comp` UCP/Chain:60 (128); `isWDN_comp` Neumann/Chain:93 (125) | = (`trunc`↔`truncC`, `isWD_of_C1`+`G 0 = 0` ↔ `isWDN_of_C1`) |
| F2 | `\|Φ\|` (Kato) | `isWD_abs` UCP/AbsW:114 (44); `isWDN_abs` Neumann/Chain:218 (45); `kinW_abs_le` AbsW:171 (20) / `kinN_abs_le` N/Chain:272 (21); `abs_mem_DomW` AbsW:164 / `abs_mem_DomN` N/Chain:266 | = |
| F3 | Half-space restriction | `isWD_cut` UCP/Cut:92 (110); `isWD_half_of_bound` UCP/HalfSpace:308 (110); `isWDN_half_of_bound` Neumann/Half:26 (110); `isWD_half_C1` HalfSpace:174 (117, **unused in code**) | `isWD_half_of_bound` = `isWDN_half_of_bound`; `isWD_cut` ~ (planes `xᵢ = t₀` vs `xᵢ = xⱼ`, slab-average vs linear bound; same cutoff argument); `isWD_half_C1` ⊂ `isWD_half_of_bound` |
| F3' | cutoffs | `cutT`/`dk_cutT`/`tendsto_cutT` Cut:33–64; `cutH`/`dk_cutH`/`tendsto_cutH` HalfSpace:81–111 | = up to the affine form `t₀ - c·x` |
| F4 | Pairs / congr | `isWD_pairs_of_bound` HK/YoungChamber:57 (29) / `isWDN_pairs_of_bound` Neumann/Half:144 (29); `IsWD.congr_right` YC:49 / `IsWDN.congr_right` N/Half:136 | = |
| F5 | Chamber restriction | `isWD_RY` HK/YoungChamber:143 (36) / `isWDN_RY` Neumann/Half:189 (37) | = (`trunc_planeY` ↔ `truncC_plane`) |
| F6 | Product rule, relabelling, Young sums | `IsWD.mul_C1` UCP/LogEst:44 (30) / `IsWDN.mul_C1` N/Chain:304 (31); `IsWD.comp_pm` Symmetry/SpinWeak:188 (18) / `IsWDN.comp_pm` N/Half:226 (18); `isWD_sumY` HK/YoungGS:58 (19) / `isWDN_sumY` Neumann/Young:32 (22); `isWD_RY_of_bound` YoungGS:285 / `isWDN_RY_of_bound` N/Young:215 | = |
| F7 | Moser core | `log_estimate_of_eq` UCP/LogEst:170 (150); `log_estimate_core` MP/NUcp:33 (80); `log_estimate_coreN` N/Ucp:166 (78); `memLp_logA` N/Ucp:144 (20, = the `hAL` block inside all three); `h1W_logTest` LogEst:322 (20) / `logTest_memN` N/Ucp:244 (20) | core/coreN =; `log_estimate_of_eq` ⊂ core (K = C∫η², plus 30 lines computing it) |
| F8 | `logTest` vanishes linearly on planes | `hφη`+`hL` blocks (≈25 lines) in `log_estimate_Y` YoungGS:389, `logData_ballY_meas` MP/NFer:93, `log_estimate_ferη` N/Fer:96 | = |
| F9 | Measure-potential bound on `ν(ρ̂(u,φ))` | blocks `hb…hE` (≈45 lines) in `logData_meas` MP/NUcp:223 and `logData_ballY_meas` MP/NFer:93 | = (bound 1 vs `max M2 1`) |
| F10 | Bosonic endgame | `gs_ne_zero_W_bos` HK/UcpBos:32 (35); `gsN_ne_zero_bos` MP/NUcp:298 (35); `gsNH_ne_zero_bos` N/Ucp:485 (37) | = (Neumann: rewrites `zetaA = 1` on `Qa`) |
| F11 | Fermionic endgame | `gs_ne_zero_WY` HK/UcpY:136 (76); `gsN_ne_zero_fer` MP/NFer:207 (76); `gsNH_ne_zero_fer` N/Fer:201 (82) | = (`a` vs `n+1`; Neumann: `zetaA` + `exists_Qa_ball`) |
| F12 | Companion transfer | `hp`,`hd`,`e1`,`e3` in `eq_PhiBY` YoungGS:354 (35) and `eq_PhiBY_meas` MP/NFer:58 (35); `eq_PhiBY_H` N/Young:269 (32) | first two =; Neumann ~ (`dWN`, `kinN2`) |
| F13 | Young states, Neumann copy | Neumann/Young:54–268 (`DuYN`, `sorted_YN`, `sum_PhiYN`, `ae_abs_*N`, `kinN_PhiY_le`, `phiY_memN`, `dWN_phiY_ae`, …) vs HK/YoungGS:90–352 | = with `dW`↦`dWN`, `a`↦`n+1` (Tier B only) |
| — | Not duplicated (keep) | UCP/ZeroSet (`LogData`, `translate_lintegral_le`), UCP/Invariant (`null_or_conull*`, `const_on_set`), UCP/Translate (`translate_identity` already tests only against `C^∞_c`), `log_estimate_gen` N/Ucp:287 (the only H⁻¹-specific part) | these are already the shared layer |

#### 2. Proposals

#### Tier A — new generic declarations; existing ones keep their statements and get new proofs

**A1. Test classes** — new file `Line/H1/Test.lean` (imports `Line/H1/Weak`; below UCP).

```lean
/-- A class of test functions for the weak `k`-th derivatives on the cube. -/
structure TestFam (n : ℕ) where
  T : Fin (n + 1) → (Cfg n → ℝ) → Prop
  c1 : ∀ {k φ}, T k φ → ContDiff ℝ 1 φ
  mul : ∀ {k θ φ}, ContDiff ℝ 1 θ → T k φ → T k (fun x => θ x * φ x)
  pm : ∀ (σ : Equiv.Perm (Fin (n + 1))) {k φ}, T k φ → T (σ⁻¹ k) (fun y => φ (pm σ⁻¹ y))
  cc : ∀ {k φ}, ContDiff ℝ 1 φ → tsupport φ ⊆ Cube n → T k φ

/-- All `C¹` functions: Dirichlet walls. -/
def TestFam.all (n : ℕ) : TestFam n

/-- `G` is the weak `k`-th derivative of `Φ` against the test class `𝒯`. -/
def IsWDT (𝒯 : TestFam n) (k : Fin (n + 1)) (Φ G : Cfg n → ℝ) : Prop :=
  MemLp G 2 (μN n) ∧ ∀ φ, 𝒯.T k φ → ∫ x, Φ x * dk k φ x ∂μN n = -∫ x, G x * φ x ∂μN n

lemma isWD_iff_isWDT {k Φ G} : IsWD k Φ G ↔ IsWDT (TestFam.all n) k Φ G := Iff.rfl

namespace IsWDT
lemma add / const_mul / sum / unique / congr_right   -- same statements as IsWD.*, 𝒯 added
lemma mul_C1 (h : IsWDT 𝒯 k f G) (hf : MemLp f 2 (μN n)) {ζ} (hζ : ContDiff ℝ 1 ζ) :
    IsWDT 𝒯 k (fun x => ζ x * f x) (fun x => ζ x * G x + dk k ζ x * f x)
end IsWDT
```

In `Neumann/Weak`: `def TestFam.face (n) : TestFam n := ⟨TestN, …⟩` and
`lemma isWDN_iff_isWDT : IsWDN k Φ G ↔ IsWDT (TestFam.face n) k Φ G := Iff.rfl`.
`IsWDT.comp_pm` goes in `Symmetry/SpinWeak` next to `mpN` (or move `mpN` to `Core/Basic`).
After this: `IsWD.mul_C1`, `IsWDN.mul_C1`, `IsWD.comp_pm`, `IsWDN.comp_pm`, `IsWD.congr_right`,
`IsWDN.congr_right` (and, outside this cluster, `IsWDN.add/const_mul/sum/unique`) become one-liners.

**A2. Chain rule from an approximating sequence** — `UCP/Chain`.

```lean
/-- `P M → Φ` in `L²`, `∂ₖP M ⇀ D` weakly in `L²` with bounded norms, and each `P M` is a
`C²` function with its classical derivative as `𝒯`-weak derivative. -/
structure WApprox (𝒯 : TestFam n) (k : Fin (n + 1)) (Φ D : Cfg n → ℝ)
    (P : ℕ → Cfg n → ℝ) : Prop where
  c2 : ∀ M, ContDiff ℝ 2 (P M)
  l2 : Tendsto (fun M => ∫ x, (Φ x - P M x) ^ 2 ∂μN n) atTop (𝓝 0)
  bdd : ∃ B, ∀ M, ∫ x, dk k (P M) x ^ 2 ∂μN n ≤ B
  weak : ∀ g, MemLp g 2 (μN n) →
    Tendsto (fun M => ∫ x, g x * dk k (P M) x ∂μN n) atTop (𝓝 (∫ x, g x * D x ∂μN n))

theorem WApprox.isWDT_comp {𝒯 : TestFam n} {k} {Φ D : Cfg n → ℝ} {P : ℕ → Cfg n → ℝ}
    (hA : WApprox 𝒯 k Φ D P) (hΦ : MemLp Φ 2 (μN n)) (hD : MemLp D 2 (μN n))
    {G G' : ℝ → ℝ} (hG : ∀ t, HasDerivAt G (G' t) t) (hG'c : Continuous G') {L : ℝ}
    (hL : ∀ t, |G' t| ≤ L) (hG0 : G 0 = 0)
    (hGP : ∀ M, IsWDT 𝒯 k (fun x => G (P M x)) (fun x => G' (P M x) * dk k (P M) x)) :
    IsWDT 𝒯 k (fun x => G (Φ x)) (fun x => G' (Φ x) * D x)

lemma wApprox_trunc {Φ} (hΦ : H1W Φ) (k) : WApprox (TestFam.all n) k Φ (dW k Φ) (fun M => trunc M Φ)
-- Neumann/Chain:
lemma wApprox_truncC {s} {Φ} (hΦ : Φ ∈ DomNS s) (k) :
    WApprox (TestFam.face n) k Φ (dWN k Φ) (fun M => truncC M Φ)
```
`isWD_comp`, `isWDN_comp` → 3 lines each. (`hG0` is kept because `G ∘ Φ ∈ L²` uses it.)

**A3. `|Φ|`** — `UCP/AbsW`.

```lean
theorem IsWDT.abs {𝒯 : TestFam n} {k} {Φ D : Cfg n → ℝ} (hΦ : MemLp Φ 2 (μN n))
    (hD : MemLp D 2 (μN n))
    (hcomp : ∀ ε > 0, IsWDT 𝒯 k (fun x => Geps ε (Φ x)) (fun x => Geps' ε (Φ x) * D x)) :
    IsWDT 𝒯 k (fun x => |Φ x|) (fun x => rsgn (Φ x) * D x)
```
`isWD_abs`, `isWDN_abs` → one-liners (`hcomp` from A2).

**A4. One half-space lemma** — `UCP/HalfSpace` (the smooth-step lemmas are there; `Cut` imports it).

```lean
/-- The half-space `{c ⬝ᵥ x < t₀}`. -/
def HalfL (c : Cfg n) (t0 : ℝ) : Set (Cfg n) := {x | c ⬝ᵥ x < t0}
noncomputable def cutL (c : Cfg n) (t0 δ : ℝ) (x : Cfg n) : ℝ :=
  smoothTransition ((t0 - c ⬝ᵥ x) / δ)
lemma contDiff_cutL / dk_cutL / tendsto_cutL      -- as for cutH, with c k in place of e_j - e_i

theorem isWDT_halfL {𝒯 : TestFam n} {F G : Cfg n → ℝ} {k} (hF : MemLp F 2 (μN n))
    (hG : IsWDT 𝒯 k F G) (c : Cfg n) (t0 : ℝ)
    (hslab : Tendsto (fun m : ℕ => ((m : ℝ) + 1) * ∫ x,
      (Ioo (t0 - 1 / ((m : ℝ) + 1)) t0).indicator 1 (c ⬝ᵥ x) * |F x| ∂μN n) atTop (𝓝 0)) :
    IsWDT 𝒯 k ((HalfL c t0).indicator F) ((HalfL c t0).indicator G)

/-- A linear bound at the plane gives the slab condition. -/
lemma slab_of_bound {F : Cfg n → ℝ} (c : Cfg n) (t0 : ℝ) {L : ℝ}
    (hL : ∀ᵐ x ∂μN n, |F x| ≤ L * |c ⬝ᵥ x - t0|) :
    Tendsto (fun m : ℕ => ((m : ℝ) + 1) * ∫ x,
      (Ioo (t0 - 1 / ((m : ℝ) + 1)) t0).indicator 1 (c ⬝ᵥ x) * |F x| ∂μN n) atTop (𝓝 0)
```
Then `Hij i j = HalfL (Pi.single i 1 - Pi.single j 1) 0` and `HalfT i t0 = HalfL (Pi.single i 1) t0`
(set-ext lemmas), and:
* `isWD_cut`, `isWD_half_of_bound`, `isWDN_half_of_bound` → ≤ 5 lines each;
* `isWD_half_C1` → `isWD_half_of_bound (memLp_cont hP.continuous) (isWD_of_C1 hP hwall k) hij …
  (abs_le_of_plane' hP hij hplane)` (move `abs_le_of_plane'` above it). **This alone deletes
  ~110 lines and needs no new declaration.**
* `cutT`, `cutH`, `dk_cutT`, `dk_cutH`, `tendsto_cut*` (blueprint) stay, proved from the `cutL` ones.

**A5. Pairs and chamber** — `HK/YoungChamber`.

```lean
theorem isWDT_pairs_of_bound {𝒯 : TestFam n} {F G} {k} (hF : MemLp F 2 (μN n))
    (hG : IsWDT 𝒯 k F G) (s : Finset (Fin (n + 1) × Fin (n + 1))) (hs : ∀ p ∈ s, p.1 ≠ p.2)
    (hL : ∀ p ∈ s, ∃ L, 0 ≤ L ∧ ∀ᵐ x ∂μN n, |F x| ≤ L * |x p.2 - x p.1|) :
    IsWDT 𝒯 k ((PairS s).indicator F) ((PairS s).indicator G)

theorem WApprox.isWDT_RY {𝒯 : TestFam n} {a k} {Ψ D : Cfg n → ℝ} {P : ℕ → Cfg n → ℝ}
    (hA : WApprox 𝒯 k Ψ D P) (hΨ : MemLp Ψ 2 (μN n)) (hD : MemLp D 2 (μN n))
    (hPk : ∀ M, IsWDT 𝒯 k (P M) (dk k (P M)))
    (hplane : ∀ M, ∀ p ∈ pY a n, ∀ x, x p.1 = x p.2 → P M x = 0) :
    IsWDT 𝒯 k ((RY a n).indicator Ψ) ((RY a n).indicator D)
```
`isWD_pairs_of_bound`, `isWDN_pairs_of_bound`, `isWD_RY`, `isWDN_RY` → one-liners.
In `HK/YoungGS`: `isWDT_sumY` (needs `𝒯.pm`), making `isWD_sumY`, `isWDN_sumY` one-liners.

**A6. Moser's estimate, boundary-free** — `UCP/LogEst`.

```lean
/-- The derivative of `logTest η u ε` given a derivative vector `D` of `u`. -/
noncomputable def logTestD (η u : Cfg n → ℝ) (D : Fin (n + 1) → Cfg n → ℝ) (ε : ℝ)
    (k : Fin (n + 1)) (x : Cfg n) : ℝ :=
  ε⁻¹ * (2 * η x * dk k η x) +
    (-1) * (η x * η x * (1 / (|u x| + ε) ^ 2 * D k x) + 2 * η x * dk k η x * Gr ε (u x))

lemma memLp_logGrad {u D η : Cfg n → ℝ} (hu : AEStronglyMeasurable u (μN n))
    (hD : MemLp D 2 (μN n)) (hu0 : ∀ᵐ x ∂μN n, 0 ≤ u x) (hη : Continuous η) {ε : ℝ}
    (hε : 0 < ε) : MemLp (fun x => η x * (D x / (u x + ε))) 2 (μN n)

/-- **Moser's logarithmic estimate, algebraic core.** No weak derivatives, no walls. -/
theorem log_estimate_alg {u : Cfg n → ℝ} (hu : MemLp u 2 (μN n)) (hu0 : ∀ᵐ x ∂μN n, 0 ≤ u x)
    {D : Fin (n + 1) → Cfg n → ℝ} (hD : ∀ k, MemLp (D k) 2 (μN n))
    {η : Cfg n → ℝ} (hη : ContDiff ℝ 1 η) {ε : ℝ} (hε : 0 < ε) {K : ℝ}
    (hlow : -K ≤ ∑ k, ∫ x, D k x * logTestD η u D ε k x ∂μN n) :
    ∑ k, ∫ x, (η x * (D k x / (u x + ε))) ^ 2 ∂μN n ≤
      4 * ∑ k, ∫ x, dk k η x ^ 2 ∂μN n + 2 * K

/-- `logTest` has derivative `logTestD`, in any test class where `η²` and `Gr ε ∘ u` do. -/
theorem IsWDT.logTest {𝒯 : TestFam n} {u : Cfg n → ℝ} {D : Fin (n + 1) → Cfg n → ℝ} {η}
    (hη : ContDiff ℝ 1 η) {ε : ℝ} (hε : 0 < ε) (hu : MemLp u 2 (μN n)) (k)
    (hζ : IsWDT 𝒯 k (fun x => η x * η x) (dk k fun x => η x * η x))
    (hg : IsWDT 𝒯 k (fun x => Gr ε (u x)) (fun x => 1 / (|u x| + ε) ^ 2 * D k x)) :
    IsWDT 𝒯 k (logTest η u ε) (logTestD η u D ε k)

/-- Pointwise facts about `logTest` for `u ≥ 0`. -/
lemma logTest_bounds {η u : Cfg n → ℝ} {ε : ℝ} (hε : 0 < ε) {x : Cfg n} (hx : 0 ≤ u x) :
    0 ≤ u x * logTest η u ε x ∧ u x * logTest η u ε x ≤ η x ^ 2 ∧
      |logTest η u ε x| ≤ η x ^ 2 / ε
```
Then `log_estimate_core` (NUcp), `log_estimate_coreN` (N/Ucp) → ~5 lines each (rewrite
`dW k (logTest …) =ᵐ logTestD …` by `dW_ae_eq`); `log_estimate_of_eq` → ~35 lines (compute
`K = C ∫ η²` with `logTest_bounds`); `h1W_logTest`, `logTest_memN`, `memLp_logA` → one-liners.
The interpretation: the estimate holds for any nonnegative `u ∈ L²` with an `L²` derivative vector
`D` for which the weak equation gives `-K ≤ Σ∫ D·∂φ`; walls enter only through `hζ`.

**A7. `logTest` near the planes** — `UCP/HalfSpace` (has `logTest` and `abs_le_of_plane'`).

```lean
lemma logTest_le_plane {η u : Cfg n → ℝ} (hη : ContDiff ℝ 1 η) (hu0 : ∀ᵐ x ∂μN n, 0 ≤ u x)
    {ε : ℝ} (hε : 0 < ε) {i j : Fin (n + 1)} (hij : i ≠ j)
    (hplane : ∀ x, x i = x j → η x = 0) :
    ∃ L, 0 ≤ L ∧ ∀ᵐ x ∂μN n, |logTest η u ε x| ≤ L * |x j - x i|
```
Replaces the `hφη`/`hL` blocks in `log_estimate_Y`, `logData_ballY_meas`, `log_estimate_ferη`.

**A8. Measure potentials: the bound on the potential term** — `MeasurePotential/NUcp`.

```lean
lemma neg_le_of_weak_eq_meas {ν : PotM} {w u φ : Cfg n → ℝ} {p : C01} {B M E : ℝ}
    (hB : ∀ᵐ x ∂μN n, ‖w x‖ ≤ B) (hM : 0 ≤ M) (huφ : Integrable (fun x => u x * φ x) (μN n))
    (h0 : ∀ᵐ x ∂μN n, 0 ≤ u x * φ x) (h1 : ∀ᵐ x ∂μN n, u x * φ x ≤ M)
    (hp : ∀ v : C01, ∫ t, iccExt v t * iccExt p t ∂vol01 = ∫ x, LN n v x * (u x * φ x) ∂μN n)
    (hel : h0W n w u φ + ν p = E * ∫ x, u x * φ x ∂μN n) :
    -((|E| + max B 0 + ‖ν‖ * (n + 1)) * M) ≤ ∑ k, ∫ x, dW k u x * dW k φ x ∂μN n
```
Used by `logData_meas` and `logData_ballY_meas` (with `M = 1`, resp. `M = max M2 1`).

**A9. Endgames** — bosonic in `UCP/Invariant`, fermionic in `HK/UcpY`.

```lean
theorem ae_ne_zero_of_logData {u : Cfg n → ℝ} (hum : AEStronglyMeasurable u (μN n))
    (hne : ¬ ∀ᵐ x ∂μN n, u x = 0)
    (hL : ∀ a : ℝ, 0 < a → a ≤ 1 / 2 →
      ∃ u' : Cfg n → ℝ, LogData u' (Qa n a) ∧ EqOn u' u (Qa n a)) :
    ∀ᵐ x ∂μN n, u x ≠ 0

theorem ae_ne_zero_of_logData_RY {a : ℕ} {u : Cfg n → ℝ} (hum : AEStronglyMeasurable u (μN n))
    (hsym : ∀ σ, YG a σ → ∀ x, u (pm σ x) = u x) (hne : ¬ ∀ᵐ x ∂μN n, u x = 0)
    (hL : ∀ x0 ∈ RY a n, ∃ r > 0, ∀ R, 0 < R → R ≤ r →
      ∃ u' : Cfg n → ℝ, LogData u' (closedBall x0 R) ∧ EqOn u' u (closedBall x0 R)) :
    ∀ᵐ x ∂μN n, u x ≠ 0
```
`EqOn` absorbs the Neumann cutoff (`u' = zetaA * u`, `= u` on `Qa n a ⊆ Va n a`). Then
`gs_ne_zero_W_bos`, `gsN_ne_zero_bos`, `gsNH_ne_zero_bos` → ~6 lines; `gs_ne_zero_WY`,
`gsN_ne_zero_fer`, `gsNH_ne_zero_fer` → ~10 lines (apply to `PhiBY`, conclude with
`PhiBY_ae_eq_abs(N)`).

**A10. Companion transfer** — `HK/YoungGS`.

```lean
lemma PhiY_phiY_transfer {a : ℕ} {Ψ φ : Cfg n → ℝ} (hΨ : Ψ ∈ DomWS (ymix a)) (hφ : H1W φ)
    (hφs : ∀ σ, YG a σ → ∀ x, φ (pm σ x) = φ x)
    (hL : ∀ p ∈ pY a n, ∃ L, 0 ≤ L ∧ ∀ᵐ x ∂μN n, |φ x| ≤ L * |x p.2 - x p.1|) (w : Cfg n → ℝ) :
    (∀ᵐ x ∂μN n, PhiY a Ψ x * phiY a φ x = PhiBY a Ψ x * φ x) ∧
      h0W n w (PhiY a Ψ) (phiY a φ) = h0W n w (PhiBY a Ψ) φ
```
Shortens `eq_PhiBY` and `eq_PhiBY_meas` (Neumann `eq_PhiBY_H` needs Tier B1).

#### Tier B — would change existing statements (flagged; needs explicit sign-off)

* **B1. Make the definitions instances.** `IsWD := IsWDT (TestFam.all n)`,
  `IsWDN := IsWDT (TestFam.face n)`, `dW`/`dWN := dWT 𝒯` (bodies are definitionally the same, but
  `IsWDN` and `dWN` are in the blueprint). Then HK/YoungGS can be stated once over `𝒯`, and
  Neumann/Young (`DuYN`, `DPhiYN`, `sorted_YN`, `sum_PhiYN`, `ae_abs_*N`, `kinN_PhiY_le`,
  `phiY_memN`, `dWN_phiY_ae`, `PhiY_sgnYN`; ~250 lines) and the `IsWDN` API in Neumann/Weak
  (~110 lines) reduce to instances. `DuYN`, `PhiY_memN`, `phiY_memN`, `dWN_phiY_ae`, `kinN_PhiY_le`
  are blueprint-referenced.
* **B2. Weaken `LogData.mem`** (UCP/ZeroSet:244, blueprint) from `H1W u` to interior derivatives
  (`IsWDT (TestFam.loc n)`, tests in `C¹_c(Cube)`, which is all `translate_lintegral_le` uses), and
  `bound` from `dW` to the chosen derivative. Neumann then needs no `zetaA` at all: delete `zetaA`,
  `Va`, `zetaA_eq_one`, `dk_zetaA`, `mem_Va_of_etaA`, `Qa_sub_Va`, `mem_Va_of_etaF`,
  `IsWDN.mul_cutoff` (blueprint); `logData_H` and `logData_fer` change statement (`u` instead of
  `zetaA * u`). ~80 lines.
* **B3. `rsgn` (UCP/AbsW:28) = `Sobolev.sgn`** (ForMathlib/Analysis/Sobolev/Weak:50), identical
  definitions; `Geps`/`tendsto_Geps'`/`abs_Geps'_le` duplicate `tendsto_sqrt_eps`,
  `tendsto_ratio_eps`, `abs_ratio_le` there. Make the scalar lemmas (and `oddExt`, which is pure
  real analysis) live once in ForMathlib (e.g. `ForMathlib/Analysis/SmoothAbs.lean`) and `rsgn`
  an abbreviation. `rsgn`, `Geps`, `oddExt` are blueprint-referenced. ~30 lines.

Checked ForMathlib/Analysis/Sobolev: `Weak.lean` is for `ℝ × ℝ` with `C_c^∞(U)` tests;
`CubeTrace`/`CubeChamber` are trace lemmas. Nothing there covers the `Cfg n`/`μN` material, and
`IsWDT` depends on `Cfg`, `μN`, `dk`, `Cube`, so it belongs in `Line/H1`, not ForMathlib.

#### 3. Estimated savings and risks

| Proposal | Lines removed (net, approx.) |
|---|---|
| A4 `isWD_half_C1` as corollary (no new declaration) | 110 |
| A4 rest (`isWDT_halfL`, `slab_of_bound`, `cutL`) | 190 |
| A2 chain rule | 115 |
| A6 Moser core (+`memLp_logGrad`, `IsWDT.logTest`, `logTest_bounds`) | 190 |
| A9 endgames (bos 45, fer 125) | 170 |
| A1/A3/A5 (`mul_C1`, `comp_pm`, `congr_right`, `abs`, pairs, `RY`, `sumY`) | 150 |
| A7 + A8 + A10 | 100 |
| **Tier A total** | **≈ 1000** (of ≈ 5800 in the 19 files) |
| Tier B1 / B2 / B3 | +360 / +80 / +30 |

Risks:
* `IsWD k Φ G` and `IsWDT (TestFam.all n) k Φ G` are definitionally equal but only after unfolding a
  structure projection; use the `Iff.rfl` bridges explicitly rather than relying on `exact`, or
  elaboration may fail or slow down.
* `TestFam.pm` fixes the relabelling convention (`φ ∘ pm σ⁻¹`, `k ↦ σ⁻¹ k`); check it against
  `IsWD.comp_pm` before approving.
* `slab_of_bound` needs `volume {t₀ - δ < c ⬝ᵥ x < t₀} ∩ Cube → 0` (and for `c = 0` the set is
  empty). It is new, but the proof is short.
* A9 changes the bosonic proofs from `null_or_conull` on `Qa` to an `EqOn` hypothesis. No
  statement changes, but `zero_set_translate` must be transported through `EqOn` (a.e. on `SP`).
* Layering: everything in Tier A sits in Line/H1, Line/UCP, Line/Symmetry or Line/HK, and
  MeasurePotential and Neumann only consume it. Nothing needs an upward import. `TestFam.face`
  lives in Neumann/Weak.
* Blueprint: every existing name is kept; the new declarations need `\lean{}` entries marked
  `(statement pending approval)`. Run `lake exe mk_all` if `Line/H1/Test.lean` is added.

---

# II. State spaces, ground states, positivity, meagre/dense


Scope: `DFT/Continuum/Line/{H1,KohnSham,Regularity,MeasurePotential,Neumann}`, `DFT/Continuum/Sine`.
Status: proposal only. Nothing here is proved. Every new or changed statement below needs approval (AGENTS §4).

`[BP]` means the declaration has a `\lean{}` in `blueprint/src/chapters/*.tex`. A `[BP]` declaration keeps its
statement and only gets a new proof (usually a one-line specialisation). None of the declarations touched is in
`docs/MAIN_RESULTS.md`.

**Correction to the brief (layering).** `check_layers.py` forbids only folder *cycles*. Neumann already imports
MeasurePotential (`Neumann/{EL,HKa,Pot,NGS,HKc}`), so in practice MeasurePotential < Neumann. Code shared by the two
can therefore live in MeasurePotential (or lower), and MeasurePotential must never import Neumann. Every target
below respects the folder order in ARCHITECTURE.md
(`Core/Free < Sine < H1 < … < KohnSham < Regularity < MeasurePotential < Neumann`).

---

#### 1. Duplicated families

| # | Family | Declarations (file:line) | Relation |
|---|---|---|---|
| F1 | closed second-difference sets | `isClosed_Cond` KS/Meagre:87 [BP]; `isClosed_Bset` KS/MeagreC1:232 [BP]; `isClosed_BsetL` MeagreC1:268 [BP]; `isClosed_BsetH` MP/MeagreN:31 [BP] | identical up to the bound `ω h` and the range `h ≤ h₀` |
| F2 | empty interior by a tent | `exists_not_Cond` Meagre:219 [BP] (202 lines); `exists_not_BsetL` MeagreC1:302 [BP] (218); `exists_not_BsetH` MeagreN:63 [BP] (230) | BsetL/BsetH are a textual copy (a 114-line diff, only the exponents r⁴/r³ vs r¹⁶/r⁹ change). Cond uses a different (fixed-width) argument but is an instance of the same result |
| F3 | nowhere dense in `SN n` | `isNowhereDense_CondS` Meagre:437 [BP] (+`interior_CondS`); `isNowhereDense_BsetS` MeagreC1:531; `isNowhereDense_BsetHS` MeagreN:298 [BP]; `isNowhereDense_BsetLS` MP/Meagre:117 [BP] | identical |
| F4 | profile identification | `mem_CondS_of_C2Dens` Meagre:444; `mem_BsetS_of_C1Dens` MeagreC1:588 | ~25 shared lines that prove `prim x t ^ 2 = K t` on `[0,1]` |
| F5 | tent function | `tentF` KS/Meagre:156 (+`tentF_nonneg`, `tentF_le_one` MeagreC1:130, `tent_far`); `tentR` Neumann/Pos:41 [BP] (+`tentR_nonneg`, `_le_one`, `_eq_zero`) | **identical definitions** `max 0 (1 - |t - m|/h)` |
| F6 | coefficient-space Rellich | `exists_subseq_adm` KS/Dense:43 [BP]; inline in `Sine.exists_min` Sine/Min:239 [BP], `exists_isGSN` MP/NGS:128 [BP], `exists_isGSNH` Neumann/NGS:224 [BP], `compact_states` Neumann/Cpt:28 [BP] | the same ~35-line block (`hbox` → `tendsto_subseq` → `lim_sum_le` → `hsym` → `hnorm` via `sum_box_ge` → `tendsto_l2`) appears 5 times |
| F7 | Neumann GS existence vs compactness | `exists_isGSNH` NGS:224 [BP] (182 lines) vs `compact_states` Cpt:28 [BP] (142) | about 110 lines copied (Cpt 37–155 = NGS 255–375); `compact_states` is the more general one |
| F8 | direct method preamble | `exists_isGSN`, `exists_isGSNH`, `Sine.exists_min`, `exists_min` MP/GS:288 [BP], `exists_minE` Neumann/GS:239 [BP] | analogous (sInf, nonempty, bounded below, minimising sequence `E + 1/(j+1)`, lower semicontinuity at the end) |
| F9 | `w`-term bounds | `abs_int_w_le` Neumann/NGS:127; inlined in `QMN_ge` MP/NEnergy:137 [BP]; `tendsto_int_w` NGS:202, inlined in `exists_isGSN` (MP/NGS ~l.260) | identical |
| F10 | scaling inequality `E·N ≤ Q` | `EM_mul_le` MP/GS:374 [BP]; `EN_mul_le` MP/NEL:127 [BP]; `EN_mul_leH` Neumann/EL:233 [BP]; `EH_mul_le` Neumann/GS:419 [BP] | analogous (same real arithmetic after `Q(cφ) = c² Qφ`) |
| F11 | Euler–Lagrange by a quadratic in `s` | `euler_lagrange` MP/GS:504 [BP]; `euler_lagrangeN` NEL:145 [BP]; `euler_lagrangeNH` Neumann/EL:251 [BP]; `euler_lagrangeE` Neumann/GS:435 [BP]; `eq_zero_of_quad` MP/GS:488 | analogous; `hsq` (the expansion of `∫(Φ+sΨ)²`) is identical in NEL and Neumann/EL |
| F12 | cut-state positivity argument | `gs_profile_pos` Regularity/Positive:288 [BP] (135 lines); `rhoHat_pos_of_ucp` MP/NPos:61 [BP] (136) | ~100 lines identical (`ΨU := (Uset univ t0).indicator Ψ`, `hUD`, `hdU/hdV`, `hcross_h0`, Rayleigh split, the two `rcases` branches). They differ only in the energy functional (`Q (settingW …) v` vs `QMN τ w ν`), how `K ≤ L|t-t₀|` is obtained, and IsGS vs IsGSN normalisation |
| F13 | `(g b - g a)² ≤ |b-a| kinM g` | `sq_sub_le_H10` MP/NPos:29 [BP]; `sq_sub_le_H1N` Neumann/Pos:386 [BP] | identical proofs. `H10 → H1N` exists (`H1N.of_H10`), but H1N lives in Neumann |
| F14 | weak derivatives | `IsWD.{zero,add,const_mul,sum,unique}` H1/Weak:78–140 (add/const_mul/sum [BP]); `IsWDN.{…}` Neumann/Weak:48–122 (same [BP]); `dW/dW_spec/dW_ae_eq` vs `dWN/…`; `DomWS` vs `DomNS` | identical up to the test class (`ContDiff ℝ 1 φ` vs `TestN k φ`) |
| F15 | tensor products are weakly differentiable | `isWD_tens` H1/WeakRep:156; `isWDN_tens` Neumann/Rep:34 [BP] | identical apart from where the boundary term vanishes (`f k` at the walls vs `φ` at the faces) |
| F16 | the density as integrals (`rhoN`) | `dens_eq_rhoNW` H1/WeakNec:73; `int_rhoN_N` Neumann/EL:49 [BP] | identical; both use only `MemLp Φ 2` and the exchange-symmetry field `.2.2` |
| F17 | bosonic product state | `nrep_bos` H1/Represent:62 [BP] body vs `dens_prodS` + `ip_prodS` H1/WeakRep:214/239 | identical (only continuity of `g` is used) |
| F18 | normalised Slater determinant | fermion half of `nrep_fer` H1/Represent:366 [BP] vs `nrepW_cont` WeakRep:328 | identical `c = (√N!)⁻¹` block |
| F19 | `∫ prodS g ² = 1` | `ip_prodS` WeakRep:239; `norm_prodS` MP/NBos:94; `integral_prodS_sq` Neumann/Rep:99 | **identical statements** (`norm_prodS` and `integral_prodS_sq` are syntactically equal) |
| F20 | Parseval on the cube | `Sine.parseval` Sine/Cube:75 [BP] vs `parsevalC` Neumann/Basis:159 [BP]; `hasSum_sq_cube` vs `hasSum_sq_cubeC`; `smd_orthonormal` vs `cP_orthonormal`; `smd_cons` vs `cP_cons` | identical up to the 1D family (`sn (k+1)` vs `cn k`) |
| F21 | completeness from Parseval | `integral_cont_mul_eq_zero`/`eN_complete` H1/Complete:81/115 vs `…zeroC`/`eC_complete` Neumann/Basis:269/304; `eN_span_orthogonal` vs `eC_span_orthogonal` | identical up to the basis |
| F22 | ground-state energy API | `gsEH`/`gsEH_le`/`gsEH_of_isGSNH`/`isGSNH_of_le` Neumann/Cpt:185–205 [BP] vs `gsErW`/`gsErW_le`/`gsErW_eq_of_isNGS` KS/Dense:103–114 | analogous (sInf API); **no merge proposed** (small, and the domains and normalisations differ) |
| F23 | weak `H¹` closure | `sqrt_dens_H1W` WeakNec:247 [BP] vs `sqrt_dens_H1N` Neumann/Dens:298 [BP]; `tendsto_rhoN_trunc` vs `tendsto_abs_sq_of_L2` | analogous (7 windows); merge only after F14 |
| — | exact-duplicate definitions | see §2.9 | |

---

#### 2. Proposals

All statements are written in the namespace and with the `open`s of their target file.

#### 2.1 Meagre machinery (F1–F4): one generic modulus set

Target: a new file `DFT/Continuum/Line/KohnSham/Baire.lean`, imported by `KohnSham/Meagre`. It imports
`KohnSham/{Basic,Prim}`. Move into it: `D2` [BP], `continuous_prim_at`, `sq_prim_sub_le` [BP], `tentF` and all its
lemmas from Meagre and MeagreC1, `exists_tent_L2`, `exists_tent_L2'` [BP], `integral_sq_le_mu1`, and `D2_perturb`
[BP]. These are moves; their statements do not change.

```lean
/-- Densities `ρ_f = (prim f)²` whose second differences are at most `ω h` for `0 ≤ h ≤ h₀`. -/
def D2Set (ω : ℝ → ℝ) (h₀ : ℝ) : Set L2I :=
  {f | ∀ t h : ℝ, 0 ≤ h → h ≤ h₀ → 0 ≤ t - h → t + h ≤ 1 →
    |D2 (fun s => prim f s ^ 2) t h| ≤ ω h}

lemma isClosed_D2Set (ω : ℝ → ℝ) (h₀ : ℝ) : IsClosed (D2Set ω h₀)

/-- **Empty interior** as soon as `ω(h) = o(√h)`: a tent of width `w` and height
`δ = √(√w · max (ω w) 0) + w` beats `ω(w)` at its apex and costs `O(δ/√w)` in `L²`. -/
theorem exists_not_D2Set {n : ℕ} {ω : ℝ → ℝ} {h₀ : ℝ} (hh₀ : 0 < h₀)
    (hω : Tendsto (fun h => ω h / √h) (𝓝[>] 0) (𝓝 0))
    {x : L2I} (hx : x ∈ SN n) (hxB : x ∈ D2Set ω h₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ SN n, ‖y - x‖ < ε ∧ y ∉ D2Set ω h₀

lemma isNowhereDense_D2Set {n : ℕ} {ω : ℝ → ℝ} {h₀ : ℝ} (hh₀ : 0 < h₀)
    (hω : Tendsto (fun h => ω h / √h) (𝓝[>] 0) (𝓝 0)) :
    IsNowhereDense (Subtype.val ⁻¹' D2Set ω h₀ : Set (SN n))

/-- A density given by a continuous profile `K` vanishing at the walls has `(prim x)² = K` on `[0,1]`. -/
lemma prim_sq_eq_of_profile {n : ℕ} (x : SN n) {K : ℝ → ℝ} (hK : ContinuousOn K (Icc 0 1))
    (hK0 : K 0 = 0) (hK1 : K 1 = 0) (hρ : rhoF x = fun u => ∫ t, iccExt u t * K t ∂vol01) :
    ∀ t ∈ Icc (0 : ℝ) 1, prim (x : L2I) t ^ 2 = K t
```

Pure topology goes to ForMathlib, in a new file `ForMathlib/Topology/Baire/NowhereDense.lean` or next to Mathlib's
`IsNowhereDense`:

```lean
theorem IsClosed.isNowhereDense_of_forall_exists_notMem {X : Type*} [PseudoMetricSpace X] {s : Set X}
    (hs : IsClosed s) (h : ∀ x ∈ s, ∀ ε > 0, ∃ y, dist y x < ε ∧ y ∉ s) : IsNowhereDense s
```

The existing declarations keep their statements. New proofs:

* `Cond_eq : Cond L = D2Set (fun h => L * h ^ 2) 1`. This is a new lemma (`h ≤ 1` follows from
  `0 ≤ t - h, t + h ≤ 1`). Similarly `BsetL_eq : BsetL L k = D2Set (L * ·) (1/(k+1))` and
  `BsetH_eq : BsetH L = D2Set (fun h => L * h ^ (5/8 : ℝ)) 1`. Each takes 2–3 lines; `Bset_eq` exists already.
* `isClosed_Cond/Bset/BsetL/BsetH`: one line each (`Cond_eq ▸ isClosed_D2Set _ _`).
* `exists_not_Cond/Bset/BsetL/BsetH`: one line each, plus a `Tendsto` side condition: `L h²/√h`, `L h/√h` and
  `L h^{5/8}/√h` → 0. A small helper covers all three:
  `tendsto_mul_rpow_div_sqrt {L p : ℝ} (hp : 1/2 < p) : Tendsto (fun h => L * h ^ p / √h) (𝓝[>] 0) (𝓝 0)`.
* `interior_CondS`, `isNowhereDense_CondS/BsetS/BsetHS/BsetLS`: each becomes one line from `isNowhereDense_D2Set`.
  `CondS`, `BsetS`, `BsetHS`, `BsetLS` stay as definitions.
* `mem_CondS_of_C2Dens`, `mem_BsetS_of_C1Dens`: use `prim_sq_eq_of_profile`; each drops to ~10 lines.
* `MP/Meagre.lean` (`isNowhereDense_BsetLS`) and `MeagreN.lean` shrink the same way. After this, MeagreN holds only
  `BsetH`, `mem_BsetH_of_holder` and the two theorems.

Flag (optional, would change `[BP]` statements): `Cond`, `Bset`, `BsetL`, `BsetH` could become `abbrev`s of
`D2Set …`, so that the `_eq` lemmas are `rfl`. Not proposed by default.

#### 2.2 Coefficient-space compactness (F6) and the direct method (F8)

Move `exists_subseq_adm` [BP] unchanged from `KohnSham/Dense` to `Sine/Min`, after `tendsto_l2`. Its statement uses
only `Adm`, `lam` and `pmI`, which are all in Sine. Add the unpacked form that the Neumann (`DirN`) callers need:

```lean
-- Sine/Min
theorem exists_subseq_l2 {s : SymT n} {c : ℕ → (Fin (n + 1) → ℕ) → ℝ}
    (hsq : ∀ j, Summable fun m => c j m ^ 2) (hn : ∀ j, ∑' m, c j m ^ 2 = 1)
    (hsym : ∀ j, InS s (c j)) (hk : ∀ j, Summable fun m => lam m * c j m ^ 2)
    {M : ℝ} (hM : ∀ j, ∑' m, lam m * c j m ^ 2 ≤ M) :
    ∃ (a : (Fin (n + 1) → ℕ) → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ Adm s a ∧
      (∀ m, Tendsto (fun j => c (φ j) m) atTop (𝓝 (a m))) ∧
      Tendsto (fun j => ∑' m, (c (φ j) m - a m) ^ 2) atTop (𝓝 0)
```

`exists_subseq_adm` becomes a one-line corollary. Callers that also need a bound for a second weight (`lamC` in
Neumann) get it from the pointwise limit with `lim_sum_le`, in one line.

The direct method goes to ForMathlib (`ForMathlib/Topology/Order/DirectMethod.lean`):

```lean
theorem exists_isMinOn_of_subseq {α : Type*} {S : Set α} (hS : S.Nonempty) (f : α → ℝ)
    (hb : BddBelow (f '' S))
    (hcpt : ∀ u : ℕ → α, (∀ k, u k ∈ S) → (∃ M, ∀ k, f (u k) ≤ M) →
      ∃ x ∈ S, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ L : ℝ, (∀ ε > 0, ∀ᶠ k in atTop, f (u (φ k)) ≤ L + ε) → f x ≤ L) :
    ∃ x ∈ S, IsMinOn f S x
```

Rewiring:

* **F7.** Move `compact_states` [BP] unchanged from `Neumann/Cpt` into `Neumann/NGS`, before `exists_isGSNH` (it
  uses only NGS material: `rhoE`, `tendsto_int_w`, `exists_weak_subseq`, …). Its interaction-energy hypothesis
  becomes `QNH`-free. `exists_isGSNH` becomes the direct method (`S` = normalised `DomN` states, `f = QNH τ w v`) +
  `QNH_ge` (kinetic bound) + `compact_states`, about 30 lines instead of 182. `Cpt.lean` keeps `gsEH`, … and
  `rhoE_eq_of_supergrad`.
* `exists_isGSN` (MP/NGS): the same shape. Extract `compact_statesW` (new, MP/NGS, the Dirichlet twin of
  `compact_states`, same signature with `DomW`, `kinW`, `rhoHat`, `PotM`) and prove `exists_isGSN` from it. Net
  saving is small (~40 lines), but the two proofs become parallel.
* `Sine.exists_min`, `exists_subseq_adm` (KS/Dense), `exists_min` (MP/GS), `exists_minE` (Neumann/GS): their
  compactness blocks call `exists_subseq_l2`. Each saves about 30 lines.
* **F9.** Move `abs_int_w_le` and `tendsto_int_w` unchanged from `Neumann/NGS` down to `H1/Weak` (they use only
  `μN`, `int_mul_L2`, `ae_bound_cont`, `int_sq`), and use them in `QMN_ge` and `exists_isGSN`.

#### 2.3 Scaling and Euler–Lagrange (F10, F11)

Pure real arithmetic. Target: `ForMathlib/Algebra/Order/Quadratic.lean` (new). Move `eq_zero_of_quad` here from
MP/GS unchanged, under the name `eq_zero_of_forall_quad_nonneg` (a rename justified by the move to ForMathlib; flag).

```lean
/-- From `E ≤ Q(cφ)` on the normalised ray to `E · N ≤ Q` (`Q, N` homogeneous of degree 2). -/
lemma mul_le_of_forall_sq_mul {E Q N : ℝ} (hN : 0 ≤ N) (hnull : N = 0 → 0 ≤ Q)
    (h : ∀ c : ℝ, c ^ 2 * N = 1 → E ≤ c ^ 2 * Q) : E * N ≤ Q

/-- First variation of a quadratic Rayleigh quotient at a normalised minimiser. -/
lemma eq_of_forall_quad_le {E b i q n : ℝ}
    (h : ∀ s : ℝ, E * (1 + 2 * s * i + s ^ 2 * n) ≤ E + 2 * s * b + s ^ 2 * q) : b = E * i
```

The four `*_mul_le` and four `euler_lagrange*` lemmas keep their statements; each proof drops to 3–6 lines. Also add
a shared `integral_add_smul_sq` to `H1/Weak`: the `hsq` expansion `∫(Φ + sΨ)² = ∫Φ² + 2s∫ΦΨ + s²∫Ψ²` for
`MemLp _ 2 (μN n)`, used by NEL and Neumann/EL.

#### 2.4 Positivity: the cut-state argument (F12, F13)

Target: `Regularity/Positive` (it already holds `slab_small`, `Uset`, `isWD_cutAll`, `pos_measure_pi`,
`not_ae_ne_of_zero_on`).

```lean
/-- **Cutting a state at `t₀`**: if its density has a profile `K ≤ L|t - t₀|` near `t₀`, then
`Ψ_U = 1_U Ψ` (`U = {xᵢ < t₀ ∀ i}`) and `Ψ - Ψ_U` are `H¹₀` states with disjoint supports and
vanishing kinetic/interaction cross term. -/
theorem cut_state {τ : Stat} {w : Cfg n → ℝ} (hw : Continuous w) {Ψ : Cfg n → ℝ}
    (hΨ : Ψ ∈ DomW τ n) {K : ℝ → ℝ}
    (hρ : ∀ v : C01, dens (settingW τ n w hw) Ψ v = ∫ t, iccExt v t * K t ∂vol01)
    (hKi : Integrable K vol01) {t0 η L : ℝ} (ht0 : t0 ∈ Ioo (0 : ℝ) 1) (hη : 0 < η)
    (hL : 0 ≤ L) (hKle : ∀ t, |t - t0| ≤ η → K t ≤ L * |t - t0|) :
    (Uset Finset.univ t0).indicator Ψ ∈ DomW τ n ∧
      (∀ x, (Uset Finset.univ t0).indicator Ψ x * (Ψ - (Uset Finset.univ t0).indicator Ψ) x = 0) ∧
      h0W n w ((Uset Finset.univ t0).indicator Ψ) (Ψ - (Uset Finset.univ t0).indicator Ψ) = 0

/-- **The split contradicts unique continuation**: abstract over the energy `Q`. -/
theorem false_of_split {τ : Stat} {Q : (Cfg n → ℝ) → ℝ} {E : ℝ} {Ψ ΨU : Cfg n → ℝ} {t0 : ℝ}
    (ht0 : t0 ∈ Ioo (0 : ℝ) 1) (hΨ : Ψ ∈ DomW τ n) (hUD : ΨU ∈ DomW τ n)
    (hU : ΨU = (Uset Finset.univ t0).indicator Ψ)
    (hQ : Q Ψ = Q ΨU + Q (Ψ - ΨU)) (hE : Q Ψ = E * ∫ x, Ψ x ^ 2 ∂μN n)
    (hge : ∀ φ ∈ DomW τ n, E * ∫ x, φ x ^ 2 ∂μN n ≤ Q φ)
    (hucp : ∀ φ ∈ DomW τ n, φ ≠ᵐ[μN n] 0 → (∀ χ ∈ DomW τ n, E * ∫ x, χ x ^ 2 ∂μN n ≤ Q χ) →
      Q φ = E * ∫ x, φ x ^ 2 ∂μN n → ∀ᵐ x ∂μN n, φ x ≠ 0) : False
```

`gs_profile_pos` [BP] and `rhoHat_pos_of_ucp` [BP] keep their statements; each becomes ~35 lines (derive `K ≤ L|t-t₀|`,
call `cut_state`, prove `hQ`, call `false_of_split`). `false_of_split` uses `ip` and the unnormalised form `hucp`,
so that the IsGS (Rayleigh quotient) and IsGSN (normalised) conventions both fit; the IsGSN side normalises
`c • ΨU` inside the `hucp` discharge, as now. Exact form of `hucp`: **open; needs the owner's preference.**

F13: move the common lemma down to `MeasurePotential/Pot`, next to `kinM` and `sq_le_interval`:

```lean
lemma sq_sub_le_kinM {g : ℝ → ℝ} (hac : AbsolutelyContinuousOnInterval g 0 1)
    (hd : IntegrableOn (fun t => deriv g t ^ 2) (Ioo (0 : ℝ) 1)) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) : (g b - g a) ^ 2 ≤ |b - a| * kinM g
```

`sq_sub_le_H10` and `sq_sub_le_H1N` (both [BP]) then have one-line proofs.

#### 2.5 Weak derivatives with a test class (F14, F15, F16)

Target: `H1/Weak`.

```lean
/-- `G` is the weak `k`-th derivative of `Φ` against the `C¹` test functions satisfying `T k`. -/
def IsWDT (T : Fin (n + 1) → (Cfg n → ℝ) → Prop) (k : Fin (n + 1)) (Φ G : Cfg n → ℝ) : Prop :=
  MemLp G 2 (μN n) ∧ ∀ φ, ContDiff ℝ 1 φ → T k φ →
    ∫ x, Φ x * dk k φ x ∂μN n = -∫ x, G x * φ x ∂μN n

namespace IsWDT
lemma zero (k) : IsWDT T k 0 0
lemma add (hΦ : MemLp Φ 2 (μN n)) (hΨ : MemLp Ψ 2 (μN n)) (hG : IsWDT T k Φ G) (hH : IsWDT T k Ψ H) :
    IsWDT T k (fun x => Φ x + Ψ x) (fun x => G x + H x)
lemma const_mul (c : ℝ) (hG : IsWDT T k Φ G) : IsWDT T k (fun x => c * Φ x) (fun x => c * G x)
lemma sum … -- as IsWD.sum
lemma unique (hT : ∀ g, ContDiff ℝ 1 g → tsupport g ⊆ Cube n → T k g)
    (hG : IsWDT T k Φ G) (hH : IsWDT T k Φ H) : G =ᵐ[μN n] H
end IsWDT

lemma isWD_iff_isWDT : IsWD k Φ G ↔ IsWDT (fun _ _ => True) k Φ G
-- Neumann/Weak:
lemma isWDN_iff_isWDT : IsWDN k Φ G ↔ IsWDT (fun k φ => ∀ x : Cfg n, (x k = 0 ∨ x k = 1) → φ x = 0) k Φ G

/-- Tensor products: the boundary term `[f_k φ]₀¹` must vanish for every admissible test. -/
theorem isWDT_tens {f : Fin (n + 1) → ℝ → ℝ} (hf : ∀ j, H1N' (f j)) (k : Fin (n + 1))
    (hbd : ∀ φ, ContDiff ℝ 1 φ → T k φ → ∀ y,
      f k 1 * φ (Fin.insertNth k 1 y) = 0 ∧ f k 0 * φ (Fin.insertNth k 0 y) = 0) :
    IsWDT T k (tens f) (tens (Function.update f k (deriv (f k))))
```

`H1N'` stands for "AC on `[0,1]` with `f, f'` in L²". That is the hypothesis `isWDN_tens` uses now. Its exact form
depends on where `H1N` can live; H1N is in Neumann, so an `H1`-level copy of its content would be needed. **Open.**
The `IsWD.*` and `IsWDN.*` lemmas keep their statements and get one-line proofs through the iff. `dW`/`dWN` stay;
only their `_ae_eq` proofs use `IsWDT.unique`.

F16, in `H1/WeakNec`:

```lean
theorem int_rhoN_of_sym {s : Sine.SymT n} {Φ : Cfg n → ℝ} (h2 : MemLp Φ 2 (μN n))
    (hsym : ∀ σ, s.G σ → ∀ᵐ x ∂μN n, Φ (pm σ x) = s.χ σ * Φ x) (htr : ∀ σ, s.G σ) (v : C01) :
    ∫ t, iccExt v t * rhoN Φ t ∂vol01 = ∫ x, (∑ k, iccExt v (x k)) * (Φ x * Φ x) ∂μN n
```

`htr` says the group is all of `Sym`, as for `τ.toSym`. If it is not needed, the conclusion uses `χ σ² = 1`; check
`ch_mul_self`. `dens_eq_rhoNW` and `int_rhoN_N` [BP] become one-liners.

#### 2.6 N-representability (F17–F19)

Target: `H1/Represent`. Move `dens_prodS` and `ip_prodS` there from `WeakRep` unchanged (they need only continuity).
Then `nrep_bos` [BP] is ~5 lines. Add:

```lean
/-- A normalised Slater determinant of continuous orthonormal orbitals has density `Σ φⱼ²`. -/
lemma slater_normalised {φ : Fin (n + 1) → ℝ → ℝ} (hφc : ∀ j, Continuous (φ j))
    (hon : ∀ i j, ∫ t, φ i t * φ j t ∂vol01 = if i = j then 1 else 0) :
    ∫ x, ((√(n + 1).factorial)⁻¹ • slater φ) x ^ 2 ∂μN n = 1 ∧
      ∀ v : C01, ∫ x, LN n v x * (((√(n + 1).factorial)⁻¹ • slater φ) x)^2 ∂μN n =
        ∫ t, iccExt v t * ∑ j, φ j t ^ 2 ∂vol01
```

`nrep_fer` [BP] and `nrepW_cont` use it. For F19, keep `ip_prodS`. Delete `norm_prodS` (MP/NBos, 3 uses) and
`integral_prodS_sq` (Neumann/Rep, 3 uses). Re-state one of them once in `H1/Represent` as
`integral_prodS_sq (hnorm : ∫ t, g t ^ 2 ∂vol01 = 1) : ∫ x, prodS (n := n) g x ^ 2 ∂μN n = 1` and use it at all
call sites (none are [BP]).

#### 2.7 Parseval and completeness on the cube (F20, F21)

Target: ForMathlib, next to `UnitCube.productVolume` (see §2.9). Use a new light file
`ForMathlib/MeasureTheory/UnitCube.lean`; CubeTrace imports Variance and is heavy.

```lean
namespace MeasureTheory.UnitCube
/-- Tensor-product Parseval: a 1D family complete for continuous functions gives a complete product family. -/
theorem parseval_prod {b : ℕ → ℝ → ℝ} (hb : ∀ k, Continuous (b k))
    (h1 : ∀ {g : ℝ → ℝ}, Continuous g →
      ∑' k, ENNReal.ofReal ((∫ t, b k t * g t ∂vol01) ^ 2) = ∫⁻ t, ENNReal.ofReal (g t ^ 2) ∂vol01) :
    ∀ (d : ℕ) {f : (Fin d → ℝ) → ℝ}, Continuous f →
      ∑' m : Fin d → ℕ, ENNReal.ofReal ((∫ x, (∏ i, b (m i) (x i)) * f x ∂productVolume d) ^ 2) =
        ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂productVolume d
theorem hasSum_sq_prod … -- the real-valued corollary (= hasSum_sq_cube / hasSum_sq_cubeC)
lemma orthonormal_prod … -- (= smd_orthonormal / cP_orthonormal)
end MeasureTheory.UnitCube
```

`Sine.parseval` and `parsevalC` [BP] become one-liners; so do `hasSum_sq_cube(C)` and `smd/cP_orthonormal`. For F21,
in `H1/Complete`:

```lean
lemma eq_zero_of_parseval {e : (Fin (n + 1) → ℕ) → HN n} (he : Orthonormal ℝ e)
    (hpar : ∀ ψ : Cfg n → ℝ, (hψ : Continuous ψ) →
      HasSum (fun m => inner ℝ (e m) ((memLp_cont hψ).toLp ψ) ^ 2) (∫ x, ψ x ^ 2 ∂μN n))
    (F : HN n) (hF : ∀ m, inner ℝ (e m) F = 0) : F = 0
```

`eN_complete`, `eC_complete`, and both `…_span_orthogonal` lemmas become short.

#### 2.8 Not proposed

F22 (gs-energy API) and F23 (`sqrt_dens_H1W` vs `sqrt_dens_H1N`). Revisit F23 after §2.5 lands, since most of its
overlap is the weak-derivative bookkeeping.

#### 2.9 Exact-duplicate definitions

| Keep | Delete | Why | Call sites to update |
|---|---|---|---|
| `tentF` (KS/Meagre, moved to `KohnSham/Baire`) | `tentR` (Neumann/Pos:41 [BP]); also rename `tentR_nonneg/_le_one/_eq_zero/_ge_half`, `continuous_tentR`, `integral_tentR_pos` to `tentF_*` (merging with existing `tentF_nonneg`, `tentF_le_one`, `tent_far`) | lower layer | 13 occurrences, all in Neumann/Pos; **blueprint `\lean{…tentR}` must change → flag** |
| `prodS` (Free/Bosons:121 [BP]) | `prodB` (Neumann/Ucp:40 [BP]), `contDiff_prodB` → `contDiff_prodS` | lowest layer | 13 occurrences in Neumann/Ucp; **blueprint `\lean{…prodB}` must change → flag** |
| `ip_prodS` + one `integral_prodS_sq` in H1/Represent | `norm_prodS` (MP/NBos:94), `integral_prodS_sq` (Neumann/Rep:99) | identical statements | 3 + 3 occurrences (MP/NBos, Neumann/Rep, Neumann/Slater) |
| `MeasureTheory.UnitCube.productVolume` (ForMathlib) | `Sine.piM` (Sine/Cube:28) | ForMathlib; both are `abbrev Measure.pi fun _ => vol01`, so the swap is definitional | 64 occurrences in 8 files (Sine/Cube 24, Neumann/Basis 19, UCP/CollisionTrace 13, Sine/Coeff 2, Sine/Cont 2, MP/Reg 2, H1/WeakRep 1, Applications/GirardeauTrace 1). Move `productVolume` (+`cubeVolume`, `mu1_eq_Icc`, `piM_eq_Icc`, `integrable_piM`, `isCompact_cubeIcc`) into the light `ForMathlib/MeasureTheory/UnitCube.lean` so that `Sine/Cube` does not import Variance |
| `Sine.box` (Sine/Min:94) | `Line.boxI` (H1/Complete:159); `mem_boxI`, `tendsto_boxI`, `pmI_mem_boxI`, `sum_boxI_cons` → `mem_box`, `tendsto_box` (merge with the inline `hbox` in Sine/Cont:134), `mem_box_pm` (exists), `sum_box_cons` | lower layer (Sine < H1) | 86 word-occurrences of `boxI` + 28 of derived names in 7 files (MP/Reg 26, H1/Complete 20, Neumann/Dens 14, MP/HKgen 10, Neumann/HKa 9, MP/Holder 6, GroundState/WeakHK 1). `boxI n M` has explicit `n`, `box K` has implicit `n`: either write `box (n := n) M` or make `n` explicit in `Sine.box` (a statement change of a non-BP def; needs approval) |
| `Real.sign` (Mathlib, `Mathlib/Basic/Real/Sign.lean`) | `Line.rsgn` (UCP/AbsW:28 [BP]) **and** `Sobolev.sgn` (ForMathlib/Analysis/Sobolev/Weak:50 [BP]) | "search Mathlib first"; same function (`Real.sign` tests `r < 0` first; propositionally equal). Add the two missing lemmas in ForMathlib: `Real.sign_mul_self (r) : Real.sign r * r = |r|` and `Real.abs_sign_le_one (r) : |Real.sign r| ≤ 1` | `rsgn`: 40 occurrences (UCP/AbsW 24, Neumann/Chain 12, Neumann/Young 4, HK/YoungGS 4); `Sobolev.sgn`: 20 in ForMathlib/Analysis/Sobolev/Weak. Proofs that `unfold … ; split_ifs` must swap branch order. **Both are `\lean{}` in the blueprint → flag.** If Mathlib is not wanted, the fallback is to keep `Sobolev.sgn` and delete `rsgn` |

---

#### 3. Estimated savings and risks

| Proposal | Lines removed (net of new code) |
|---|---|
| 2.1 Meagre | ~550 (three tent proofs of 200–230 lines → one of ~240; 4× isClosed, 4× nowhere dense, profile) |
| 2.2 Compactness / direct method / F9 | ~300 (F7 ~150, Rellich block 4× ~30, `w`-bounds ~35) |
| 2.3 Scaling / EL | ~70 |
| 2.4 Positivity cut + F13 | ~120 |
| 2.5 Weak derivatives / tens / rhoN | ~130 |
| 2.6 N-rep | ~60 |
| 2.7 Parseval / completeness | ~130 |
| 2.9 Exact duplicates | ~60 |
| **Total** | **≈ 1 400 lines** (out of ≈ 10 000 in the 26 files examined) |

Risks:

1. **Blueprint churn.** `tentR`, `prodB`, `rsgn` and `Sobolev.sgn` are `\lean{}`-referenced, so deleting them needs
   blueprint edits (`checkdecls` is enforcing). Every other change keeps [BP] names and statements.
2. **`exists_not_D2Set`** is the only genuinely new mathematics, and it is the largest proof. Its `Tendsto`
   hypothesis is stronger than the three instances need, but it is the natural one (`ω = o(√h)`; H¹ densities are
   only ½-Hölder). The `δ` choice needs care (positivity, `δ ≤ 1`, normalisation `λ² ≥ ½`), and the heartbeat budget
   (now 10⁶ per copy) moves to one place.
3. **The `false_of_split` hypothesis shape** (IsGS Rayleigh quotient vs IsGSN normalised) is the most likely place
   for the abstraction to fight one caller; it needs owner input. An alternative is to share only `cut_state`
   (~60 lines saved instead of ~100).
4. **`IsWDT`** adds a definition parallel to two [BP] definitions (IsWD/IsWDN stay). It pays off only if F15/F16/F23
   use it too. The `H1N'` placement (H1N lives in Neumann) is unresolved.
5. **Import weight.** `Sine/Cube` switching to ForMathlib `productVolume` must not pull in `CubeTrace` (Variance).
   Hence the new light `UnitCube.lean`; CubeTrace then imports it.
6. **Moves vs. "one concern per commit"** (AGENTS §7). Plan: separate commits for (a) pure moves (D2/tent to Baire,
   `exists_subseq_adm` to Sine/Min, `compact_states` to NGS, `abs_int_w_le/tendsto_int_w` to H1/Weak), (b) new
   generic lemmas once approved, (c) reproofs, (d) duplicate-definition removals with their blueprint edits. Run
   `lake exe mk_all`, `gen_module_index --check` and `checkdecls` each time.
7. **Elaboration differences.** `box (n := n)` vs `boxI n` and `Real.sign` vs `rsgn` branch order can break `simp`
   calls that unfold definitions. Expect local proof repairs at the listed call sites.

---

# III. Pair density and interacting HK


Scope: `Line/MeasurePotential/{Pair, HKgen, HKend, NHKc}` (MP) and `Line/Neumann/{HKa, HKb, HKc}` (Neu).
Prefix `DFT/Continuum/Line/` is omitted below. A `*` after a name means the declaration is in `blueprint/lean_decls`,
so its statement stays as it is and it may only get a new proof. None of the cluster's declarations is in
`docs/MAIN_RESULTS.md`.

#### 0. Layering: the starting point differs from the brief

The brief says neither folder may import the other. **Neumann already imports MeasurePotential** in 5 files:
`Neumann/HKa → MP/HKgen`, `Neumann/HKc → MP/HKend`, `Neumann/EL → MP/NEL`, `Neumann/NGS → MP/NGS`,
`Neumann/Pot → MP/GS`. `check_layers.py` accepts this because it only rejects cycles. Neumann uses about 30 MP
declarations (`PotM`, `kinM`, `primP`, `exists_weak_subseq`, `pot_eq_of_integral`, `FF`, `dk_FF`,
`integral_abs_mul_le`, `integrable_x0_sq_of`, `sum_ae_zero_of`, `product_identity`, `boxU`, `bump01`, …).
In this cluster, `HKb` already calls `FF`, `contDiff_FF`, `dk_FF` and `integral_abs_mul_le` from MP, and `HKc` calls
`integrable_x0_sq_of`, `sum_ae_zero_of` and `product_identity` from MP. So some of the copying was not needed even
under today's imports. For example, `hP` was already in scope when `hQ` was written.

The targets below go **down**: to `ForMathlib`, or to a new file `Line/H1/Marginal.lean` that both folders can import.
They stay valid if the owner later cuts the Neumann→MP edge. Two families (§2.6 and §2.7) depend on things that live
in MP (`boxU`, `product_identity`, `tentF` users, `IsMeas01`). Under the current DAG they can stay in MP. Cutting the
edge would need either a new folder `Line/Pair` (ARCHITECTURE item 7, before both) or a wider move, which is out of
scope here.

#### 1. Duplicated families

| # | Family | MeasurePotential | Neumann | Relation |
|---|---|---|---|---|
| F1 | pair marginal `∫ F(t,(u in slot j, z)) dz` | `hP` Pair:210 (with `X^2` built in), `continuous_hP` :213, `continuous_hP_left` :226, `abs_hP_le` :230 (bound `∀ x`) | `hQ` HKb:69, `continuous_hQ` :72, `continuous_hQ_left` :623, `abs_hQ_le` :84 (bound on `CubeC`, `t u ∈ Icc`) | `hP X = hQ (X^2)` definitionally. `continuous_*`: identical. `abs_*`: neither implies the other (the hP version needs no `t, u ∈ Icc`). |
| F1 | expanding `Σ_j g(y_j)` | `TX_eq` Pair:251 (needs bounds `CX`, `Cf`) | `mF_mulG` HKb:104 (needs no bounds) | `TX_eq` = `N *` (`mF_mulG` at `F = X^2`); `hQ` version is more general |
| F1 | `L¹` slice estimate | `integral_abs_hP_sub_le` Pair:312 (needs bounds) | `integral_abs_hQ_sub_le` HKb:414 (needs no bounds) | special case; the `hQ` version is more general |
| F1 | integrability helpers | `integrable_bdd_cont` Pair:244 (finite measure, global bound) | `integrable_cube'_Ioo` HKb:96 (continuous on a compact closure) | analogous |
| F1 | marginal `mF F t = ∫ F(t,y) dy` | written out inline (`rhoHat_eq_marg`* Pair:170, `TX`*, `integral_abs_sq_sub_le_SH` HKgen:385); `continuous_integral_cube'` H1/Density:49 | `mF` Neumann/DensD:124, `continuous_mF` HKb:57 (re-proves `continuous_integral_cube'`) | `continuous_mF` is a one-line instance of `continuous_integral_cube'`; `mF` itself has no Neumann content |
| F2 | test function `C01` from a continuous `f` | `fP` Pair:76, `ext_fP` :79, `fP_ext` HKend:248 | `potOf` Neumann/DensD:52, `ext_potOf` :55 | identical up to which argument is explicit |
| F3 | Cauchy–Schwarz | `integral_abs_mul_le`* HKgen:332 (on `Cube'`, continuous; proved via `le_two_sqrt_of_forall`) | `integral_abs_mul_le_mu1` HKb:439 (`vol01`, `MemLp`), `int_abs_mul_sqrt_le` HKb:628 | both are special cases of Hölder (p = 2) on any measure. Outside the cluster, the same `integral_mul_le_Lp_mul_Lq_of_nonneg` block is pasted into `H1/WeakNec:140` and `Neumann/Dens:150`. |
| F4 | `L¹` extension: identity for continuous weights ⇒ identity for `L¹` weights | `int_rhoHat2_L1`* HKend:394 (about 110 lines), `int_rhoHat2_sym`* :505 | `int_rhoE2_L1N`* HKc:635 (about 110 lines) | **line-for-line copies.** They differ only in `p`, in how the `C01` test is built, and in the marginal bound `B`. |
| F4 | marginal bound | inside `integrable_x0_sq`* HKend:354 (`‖ρ̂‖/N`) | `marg_le_N` HKc:621 (`‖evE‖‖ρ‖/N`) | analogous (both feed `integrable_x0_sq_of`*) |
| F5 | Cauchy limit of pair densities along truncations | `exists_pair_density`* HKgen:440 (about 155 lines), `dist_toL1` :429 | `exists_R_succ`* HKc:210 (about 195 lines), `cauchySeq_of_dist_le_add` :187, `sqrt_add_le'` :198, `tendsto_sqrt_mul` :202 | analogous overall. The pure-`L¹` sub-arguments are copies: the Cauchy sequence, the limit `R`, and `∫ g r_M → ∫ g R` for bounded `g`. |
| F5 | base case `N = 1` | `TG_zero` HKend:46, `exists_pair_density'`* :66 | `dE2_rhoE_one`* HKc:408, `exists_R`* :428 | analogous (different codomains) |
| F6 | kinetic energy along truncations | `kinW_congr` HKgen:26, `kinW_eq_tsum`* :42, `trunc_memW` :46, `tendsto_kinW_sub_trunc`* :50, `tendsto_sq_sub_trunc` :77 | `kinN_congr` HKa:27, `kinN_eq_tsum` :39, `truncC_memN` :34, `tendsto_kinN_sub_truncC`* :47, `tendsto_sq_sub_truncC` :73 | same proofs with `(lam, cN, trunc)` swapped for `(lamC, cC, truncC)`. The `boxI` tail argument is verbatim. |
| F6 | `T(ζY)` bound | `kinW_mul_le`* HKgen:82 | `kinN_mul_le` HKa:80 | verbatim up to `dW` vs `dWN` |
| F7 | `H¹` size `S` | `SH`* :165, `SH_nonneg` :167, `kinW_add_le` :178, `SH_add_le` :193, `SH_neg` :205, `SH_mul_le` :216 | `SHN` HKa:112, `SHN_nonneg` :114, `kinN_add_le` :124, `sq_int_add_le` :133, `SHN_add_le` :140, `SHN_smul` :120, `SHN_mul_le` HKc:118, `SHN_sub_le` :136 | analogous. `SHN_smul` is more general than `SH_neg`. `SHN_mul_le` has the better constant: `2(Z²+Z'²)` against `3Z²+2Z'²`. |
| F8 | bilinear algebra of mixed densities | `int_ext_sub` :114, `pf_sub_left` :125, `rhoHat2_sub_left` :134, `rhoHat2_sub_right` :140, `rhoHat_sub` :150 | `pfN_add_left`/`smul_left`/`comm` HKa:176–188, `rhoE2_add_left`/`smul_left`/`comm`/`self` :191–211, `rhoE2_sub_left`/`right`, `rhoE_sub_eq` HKc:143–152 | analogous (codomain `C01` vs `H1E`; pairing `pf (settingW …)` vs `pfN`). Not worth abstracting. |
| F8 | size of mixed densities | `abs_rhoHat2_le_SH` HKgen:172, `rhoHat_le`* NHKc:125, `abs_rhoHat2_le_H1`* :136, `rhoHat2_sq_le`* :104 | `norm_rhoE_le` HKa:149, `norm_rhoE2_le_add` :215, `norm_rhoE2_le`* :232, `fnE_rhoE_le` HKb:472, `mF_sq_le` :484 | analogous (sup norm by pointwise Cauchy–Schwarz vs `H¹` norm by polarisation) |
| F9 | symmetric multipliers | `mem_FF_mul`* Pair:46 (χ = `FF f`), `mem_mul_sym` HKend:374 (any symmetric χ); `integral_sym_xk` Pair:55 (pointwise symmetry), `integral_xk_ae` HKend:367 (a.e. symmetry); `sq_sym_ae_of` :381, `Dom_sq_pm` HKgen:368 | `mul_memN` HKc:111; the same proof again inline in `int_rhoE2_FF` HKb:170; symmetry of `X·X` inline 3× (HKb:178, :278, :461) | `mem_FF_mul` ⊂ `mem_mul_sym`; `integral_sym_xk` ⊂ `integral_xk_ae`; `mul_memN` is `mem_mul_sym` with `dW`→`dWN` |
| F10 | end of the HK proof: normalised tent, `∫ η e = 0`, then `product_identity` | `D_vanish`* HKend:903–929 | `D_eq_zero_of_gs`* HKc:783–835 | the tent and `hκ` blocks are verbatim (with `a` vs `0`) |
| F11 | Fubini helpers for the β part | — | `integrable_hQ_beta` HKc:161. The same integrability block is re-proved in `swap_beta` HKb:243, in `D_smooth` HKb:353 (`hmeas`) and in `int_beta_abs_le` HKb:526 (with `|·|`). | duplication inside Neumann |
| F12 | dividing by the density | `D_eq_integral`* HKend:260 (`ρ̂ > 0` only inside) | `D_eq_integral_d`* HKc:600 (`ρ ≥ c` on `[0,1]`) | analogous, different hypotheses; no merge |
| F12 | other analogues | `rhoHat_eq_marg`* Pair:170; `integral_abs_rX_sub_le`* Pair:354; `hk_meas_N`* HKend:999; `bump01_eq_one` HKend:118 | `mF_sq_eq` HKb:458; `integral_abs_RfD_sub_le`* HKb:641; `hkNH`* HKc:852; `bump01_eventually_one` HKc:449 | analogous; no merge (except optionally the `bump01` pair) |

#### 2. Proposed merges (statements for approval)

Unless stated otherwise, every new declaration is in `namespace DFT.Continuum.Line`, with variables
`{n m : ℕ} {τ : Stat}`.

#### 2.1 F1: one marginal calculus (`hQ`) in a new file `Line/H1/Marginal.lean`

New file. It imports `DFT.Continuum.Line.H1.WeakNec`, which brings in `integrable_cons_prod`, `integral_cube_cons'`,
`continuous_integral_cube'`, `integrableOn_cube'` and `integral_cube_insertNth`. It is below both MP and Neu.

**Moved unchanged** (pure relocation, no call-site edits since the namespace is the same):
- from `Neumann/DensD`: `mF`, `integrable_mF`;
- from `Neumann/HKb`: `exists_bound_cubeC`, `mem_cubeC_cons_ins`, `mem_cubeC_cons`, `continuous_mF` (new proof:
  `continuous_integral_cube' (hF.comp continuous_cons_pair)`), `hQ`, `continuous_hQ`, `continuous_hQ_left`,
  `abs_hQ_le`, `integrable_cube'_Ioo`, `mF_mulG`, `integrable_mF_cont`, `mF_add`, `mF_mul_coord0`,
  `integral_abs_hQ_sub_le`, `mF_abs_sq_sub_le`;
- from `MP/HKgen`: `integral_abs_mul_le`* (statement unchanged).

**New:**
```lean
lemma abs_hQ_le_of_forall {F : Cfg (m + 1) → ℝ} {C : ℝ} (hC : ∀ x, |F x| ≤ C)
    (j : Fin (m + 1)) (t u : ℝ) : |hQ F j t u| ≤ C
```
**In `MP/Pair`:**
- `hP` becomes `noncomputable abbrev hP (X : Cfg (m + 1) → ℝ) (j : Fin (m + 1)) (t u : ℝ) : ℝ := hQ (fun x => X x ^ 2) j t u`.
  This keeps the body of `rX`* untouched; see §5 for the alternative.
- **Deleted:** `continuous_hP`, `continuous_hP_left`, `abs_hP_le`, `integral_abs_hP_sub_le`. Callers use
  `continuous_hQ (hX.pow 2) j`, `abs_hQ_le_of_forall (fun x => by …|X x|^2 ≤ CX^2…)` and
  `integral_abs_hQ_sub_le (hX.pow 2) (hX'.pow 2) j t`. There are 18 call sites, all in Pair and HKgen.
- `TX_eq` (not in the blueprint) is restated without its unused bounds and proved from `mF_mulG`:
```lean
lemma TX_eq {X : Cfg (m + 1) → ℝ} (hX : Continuous X) {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    TX X f t = ((m + 1 : ℕ) + 1) * ∑ j, ∫ u, f u * hP X j t u ∂vol01
```

#### 2.2 F2: a single `C01` constructor

Keep `fP`/`ext_fP`/`fP_ext`; they appear in the statements of `rhoHat2_FF`*, `TG`* and `D_eq_integral`*. Move them to
`Line/H1/Marginal.lean`. **Delete** `potOf`/`ext_potOf` (`Neumann/DensD`) and rewrite their 17 call sites
(DensD, HKc) as `potOf v hv ↦ fP hv`. `integral_ext_potOf` is renamed `integral_ext_fP`.

#### 2.3 F3: Cauchy–Schwarz in `ForMathlib/MeasureTheory/Integral/MeanInequalities.lean` (new)

```lean
theorem MeasureTheory.integral_abs_mul_le_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : α → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    ∫ x, |a x * b x| ∂μ ≤ √(∫ x, a x ^ 2 ∂μ) * √(∫ x, b x ^ 2 ∂μ)
```
- Delete `integral_abs_mul_le_mu1` (1 caller). `int_abs_mul_sqrt_le` gets a 4-line proof.
- `integral_abs_mul_le`* gets a new proof: `MemLp` on `volume.restrict (Cube' n)` of a continuous function, then
  `Real.sqrt_mul`.
- Optional, outside the cluster: the `bound` blocks of `H1/WeakNec:140` and `Neumann/Dens:150` (the second is the
  general `tendsto_abs_sq_of_L2`, the first its special case at `trunc`) could use it too.

#### 2.4 F4: the `L¹` extension proved once (`Line/H1/Marginal.lean`)

Move `integrable_of_cons_prod`, `integrable_x0_sq_of`*, `integral_xk_ae` and `sq_sym_ae_of` there from `MP/HKend`,
unchanged. Also move `ae_cube` (Symmetry/SpinWeak:185) down to `Core/Basic` and `ae_cube_x0` (Pair:87) to Marginal.
`ae_cube` is a one-liner that sits needlessly high. New:
```lean
/-- `∫ (Σₖ u(xₖ)) Φ (χ Φ) = N ∫ u(x₀) χ Φ²` for a.e.-symmetric `χ Φ²`. -/
lemma integral_sum_mul_sq_sym {Φ χ : Cfg n → ℝ} (hΦ : MemLp Φ 2 (μN n)) (hχ : Continuous χ)
    {Cχ : ℝ} (hχb : ∀ x, |χ x| ≤ Cχ)
    (hG : ∀ σ, ∀ᵐ x ∂μN n, χ (pm σ x) * Φ (pm σ x) ^ 2 = χ x * Φ x ^ 2) (u : C01) :
    ∫ x, (∑ k, iccExt u (x k)) * (Φ x * (χ x * Φ x)) ∂μN n =
      (n + 1) * ∫ x, iccExt u (x 0) * (χ x * Φ x ^ 2) ∂μN n

/-- From `C([0, 1])` weights to `L¹` weights, given a bound on the marginal of `Φ²`. -/
theorem integral_mul_eq_of_forall_C01 {Φ χ : Cfg n → ℝ} (hΦ : MemLp Φ 2 (μN n))
    (hχ : Continuous χ) {Cχ : ℝ} (hχb : ∀ x, |χ x| ≤ Cχ) {B : ℝ}
    (hB : ∀ᵐ t ∂vol01, ∫ y in Cube' n, Φ (Fin.cons t y) ^ 2 ≤ B) {p : C01}
    (hp : ∀ u : C01, ∫ t, iccExt u t * iccExt p t ∂vol01 =
      (n + 1) * ∫ x, iccExt u (x 0) * (χ x * Φ x ^ 2) ∂μN n)
    {e : ℝ → ℝ} (he : Integrable e vol01) :
    ∫ t, e t * iccExt p t ∂vol01 = (n + 1) * ∫ x, e (x 0) * (χ x * Φ x ^ 2) ∂μN n
```
New in `MP/HKend`, extracted from the proof of `integrable_x0_sq`*:
```lean
lemma marg_sq_le_rhoHat {Φ : Cfg n → ℝ} (hΦ : Φ ∈ DomW τ n) :
    ∀ᵐ t ∂vol01, ∫ y in Cube' n, Φ (Fin.cons t y) ^ 2 ≤ ‖rhoHat τ Φ‖ / (n + 1)
```
Resulting proofs (statements unchanged):
- `int_rhoHat2_sym`* becomes `rw [int_rhoHat2 …]; exact integral_sum_mul_sq_sym …`;
- `int_rhoHat2_L1`* becomes `integral_mul_eq_of_forall_C01 hΦ.1 hχ.continuous hχb (marg_sq_le_rhoHat hΦ) (int_rhoHat2_sym hw hΦ hχ hχb hχs) he`;
- `int_rhoE2_L1N`* becomes the same call with `(marg_le_N hΦ)` and `fun u => (int_rhoE2 …).trans (integral_sum_mul_sq_sym …)`;
- `integrable_x0_sq`* becomes `integrable_x0_sq_of hΦ.1 (marg_sq_le_rhoHat hΦ) hu`.

#### 2.5 F5: `L¹`-Cauchy limits in `ForMathlib/MeasureTheory/Function/L1Space.lean` (new)

```lean
theorem MeasureTheory.exists_integrable_tendsto_of_integral_abs_sub_le {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {r : ℕ → α → ℝ} (hr : ∀ M, Integrable (r M) μ)
    {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    (hd : ∀ M K, ∫ a, |r M a - r K a| ∂μ ≤ f M + f K) :
    ∃ R : α → ℝ, Integrable R μ ∧ Tendsto (fun M => ∫ a, |r M a - R a| ∂μ) atTop (𝓝 0)

theorem MeasureTheory.tendsto_integral_mul_of_integral_abs_sub {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ} (hg : AEStronglyMeasurable g μ) {C : ℝ} (hC : ∀ a, |g a| ≤ C)
    {r : ℕ → α → ℝ} {R : α → ℝ} (hr : ∀ M, Integrable (r M) μ) (hR : Integrable R μ)
    (h : Tendsto (fun M => ∫ a, |r M a - R a| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun M => ∫ a, g a * r M a ∂μ) atTop (𝓝 (∫ a, g a * R a ∂μ))

theorem Real.sqrt_add_le_sqrt_add_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : √(x + y) ≤ √x + √y
```
(The last lemma is `sqrt_add_le'` from HKc:198 under a new name; I found nothing similar in Mathlib.)
- Delete `dist_toL1` (HKgen), `cauchySeq_of_dist_le_add` and `sqrt_add_le'` (HKc). `cauchySeq_of_dist_le_add`
  becomes part of the first proof.
- `exists_pair_density`* and `exists_R_succ`* get new proofs. HKgen's Cauchy bound
  `C0 √(S(P_M−P_K) S(P_M+P_K))` has to be put in `f M + f K` form, with
  `f M = C0 √B2 √(2 s_M)` (as in HKc).
- Not merged: the rest of the two proofs (the `SH`/`SHN` bookkeeping and the `TG` vs `D_smooth` limits) uses different
  objects.

#### 2.6 F6: kinetic-energy lemmas (`Line/H1/Complete.lean`, where `boxI` and `tendsto_boxI` already live)

```lean
lemma tsum_mul_sq_ite_boxI {l c : (Fin (n + 1) → ℕ) → ℝ} (h : Summable fun m => l m * c m ^ 2)
    (M : ℕ) : ∑' m, l m * (if m ∈ boxI n M then 0 else c m) ^ 2 =
      ∑' m, l m * c m ^ 2 - ∑ m ∈ boxI n M, l m * c m ^ 2

lemma tendsto_tsum_sub_sum_boxI {a : (Fin (n + 1) → ℕ) → ℝ} (ha : Summable a) :
    Tendsto (fun M => ∑' m, a m - ∑ m ∈ boxI n M, a m) atTop (𝓝 0)
```
And in `Line/H1/Weak.lean`, a lemma that does not depend on the boundary condition:
```lean
lemma sum_integral_sq_mul_le {Y : Cfg n → ℝ} (hY : MemLp Y 2 (μN n))
    {G G' : Fin (n + 1) → Cfg n → ℝ} (hG : ∀ k, MemLp (G k) 2 (μN n))
    {ζ : Cfg n → ℝ} (hζ : ContDiff ℝ 1 ζ) {Z Z' : ℝ} (hZ : ∀ x, |ζ x| ≤ Z)
    (hZ' : ∀ k x, |dk k ζ x| ≤ Z')
    (hG' : ∀ k, G' k =ᵐ[μN n] fun x => ζ x * G k x + dk k ζ x * Y x) :
    ∑ k, ∫ x, G' k x * G' k x ∂μN n ≤
      2 * Z ^ 2 * ∑ k, ∫ x, G k x * G k x ∂μN n + 2 * (n + 1) * Z' ^ 2 * ∫ x, Y x ^ 2 ∂μN n
```
With these, `tendsto_kinW_sub_trunc`*, `tendsto_kinN_sub_truncC`*, `kinW_mul_le`* and `kinN_mul_le` each have a
proof of about 6 lines. Also move `sq_int_add_le` (HKa:133) to `H1/Weak` and reuse it in `SH_add_le`.

#### 2.7 F10: the end of the HK proof (stays next to `product_identity` in `MP/HKend`)

```lean
theorem integral_mul_eq_zero_of_sum_ae_zero {e : ℝ → ℝ} (he : Integrable e vol01) {a : ℝ}
    (ha : 0 ≤ a) (ha2 : a < 1 / 2) (hsum : ∀ᵐ x ∂μN n, x ∈ boxU n a → ∑ k, e (x k) = 0)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφ0 : ∀ t, t ∉ Ioo a (1 - a) → φ t = 0) :
    ∫ t, φ t * e t ∂vol01 = 0
```
- `D_vanish`* drops its tent block.
- `D_eq_zero_of_gs`* drops the tent block and `hκ`; it keeps the clamp `χ ∘ max 0 ∘ min 1` and `ae_eq_zero_of_test1`.

#### 2.8 F9 and F11: smaller items

- `mem_mul_sym` moves from HKend to Pair. `mem_FF_mul`* gets the proof
  `mem_mul_sym hΦ (contDiff_FF hf) (FF_pm f)`.
- Delete `integral_sym_xk`; its 4 callers in Pair use `integral_xk_ae (fun σ => ae_of_all _ (hG σ))`.
- `mul_memN` moves from HKc to `Neumann/EL` (before HKb) and replaces the inline copy in `int_rhoE2_FF`. The three
  inline `X·X`-symmetry proofs in HKb use a new
  `lemma mul_self_sym_ae_of {Φ : Cfg n → ℝ} (hs : ∀ σ, ∀ᵐ x ∂μN n, Φ (pm σ x) = ch τ σ * Φ x) (σ) : ∀ᵐ x ∂μN n, Φ (pm σ x) * Φ (pm σ x) = Φ x * Φ x`
  in Marginal, next to `sq_sym_ae_of`.
- `integrable_hQ_beta` moves from HKc to HKb and is used in `swap_beta`, `D_smooth` (`hQDi`) and `int_beta_abs_le`.
  For the last of these, add the `|·|` version
  `integrable_abs_mul_abs_hQ_sub {β} (hβ : Integrable β vol01) {F F'} (hF) (hF') (j) : Integrable (fun z : ℝ × ℝ => |β z.1| * |hQ F j z.1 z.2 - hQ F' j z.1 z.2|) (vol01.prod vol01)`.
- Optional: state `bump01_eventually_one` for `t` in a neighbourhood of `Icc 0 1` and derive `bump01_eq_one` from it.

#### Not merged (analogous only)

F7 (`SH`/`SHN`) and F8 (bilinearity and norms) work on different weak derivatives (`dW` vs `dWN`), different
codomains (`C01` vs `H1E`) and different pairings. Merging them would require either an abstract "weak-derivative
system" or moving `Neumann/Weak` (`IsWDN`, `kinN`, `kinN_eq_kinW`) down to `Line/H1`. Only after such a move could
`SH` be identified with `SHN` on `H¹₀`. Not proposed now. F12: no merge.

#### 3. Estimated savings and risks

| Item | Deleted | Added | Net |
|---|---|---|---|
| 2.1 hP/hQ, TX_eq, continuous_mF | ~105 | ~10 | **~95** |
| 2.2 fP/potOf | ~8 | 0 | ~8 |
| 2.3 Cauchy–Schwarz | ~35 | ~15 | ~20 (another ~40 with WeakNec/Dens) |
| 2.4 L¹ extension (2 × ~110 lines) | ~230 | ~100 | **~130** |
| 2.5 L¹ Cauchy limit | ~75 | ~40 | ~35 |
| 2.6 kinetic / truncation | ~95 | ~45 | ~50 |
| 2.7 tent tail | ~60 | ~35 | ~25 |
| 2.8 small items | ~55 | ~10 | ~45 |
| **Total** | | | **~400 lines** (≈ 9 % of the 4,318 lines in the 7 files) |

Risks:
- **Different boundedness hypotheses.** `abs_hP_le` bounds `F` everywhere; `abs_hQ_le` bounds it on `CubeC`, for
  `t, u ∈ Icc`. The Pair callers integrate over `ρ.prod vol01` against *all* `p`, so they need the everywhere version.
  That is why `abs_hQ_le_of_forall` is added rather than reusing `abs_hQ_le`.
- **`ContDiff` vs `Continuous`.** All the merged marginal lemmas need only `Continuous`. The HKb callers pass
  `hX1.continuous`, which is cheap. `kinN_mul_le`/`kinW_mul_le` keep `ContDiff ℝ 1 ζ`, which `dk` needs.
- **`X x * X x` vs `X x ^ 2`.** MP writes `X x ^ 2` and Neumann writes `X x * X x`. Instantiating `hQ` at
  `fun x => X x ^ 2` is definitionally fine. Reusing `sq_sym_ae_of` in HKb needs `sq`/`mul_self` rewrites or the new
  `mul_self_sym_ae_of`.
- **Unification through `abbrev hP`.** `exact continuous_hQ …` should succeed by unfolding; `rw`/`simp` with the `hQ`
  lemmas on `hP` terms will need `simp only [hP]` first. If that becomes noisy, take the §5 alternative.
- **`n = 0`.** `integral_mul_eq_zero_of_sum_ae_zero` must hold for `N = 1`; `product_identity` already does.
- **`IsMeas01` vs `vol01`.** I did **not** propose unifying `integral_abs_rX_sub_le`* with `int_beta_abs_le` (a
  finite measure `ρ` against the weight `|β| dt`). It would need `vol01.withDensity |β|` and an `IsMeas01` instance for
  it, which costs about as much as it saves.
- **Main-result safety.** Every starred declaration keeps its statement; only proofs change.
  `integrable_x0_sq_of`*, `integral_abs_mul_le`*, `FF`* and `mem_FF_mul`* move file but keep their names, so
  `checkdecls` is unaffected.
- **Index and CI.** New or moved files need `lake exe mk_all` and `scripts/gen_module_index.py`, plus the `import`
  edits in Pair, HKgen, HKend, DensD, HKb and HKc.

#### 4. File renames

Current names are opaque (`HKa/b/c`, `HKgen`, `HKend`, `NHKc`). None of the proposed names repeats its folder name.

| Now | Proposed | Content |
|---|---|---|
| `MeasurePotential/Pair.lean` | keep `Pair.lean` | `FF`, `TX`, `rhoHat2_FF`, the Fubini identity `intCLM_TXP` |
| `MeasurePotential/HKgen.lean` | `PairLimit.lean` | truncations in `H¹`, `SH`, continuity of `TG`, `exists_pair_density` |
| `MeasurePotential/HKend.lean` | `InteractingHK.lean` | steps (E)–(H), `hk_meas_N`, `hk_meas_N_dens` |
| `MeasurePotential/NHKc.lean` | `ContinuousHK.lean` | `hk_cont_dir`, `hk_cont_pert`, pointwise Cauchy–Schwarz |
| `Neumann/HKa.lean` | `SizeBounds.lean` | truncations in `H¹`, `SHN`, `norm_rhoE2_le` |
| `Neumann/HKb.lean` | `PairSmooth.lean` | `D_smooth`, `RfD`, `integral_abs_RfD_sub_le` |
| `Neumann/HKc.lean` | `HK.lean` | `exists_R`, `D_eq_zero_of_gs`, `hkNH` |
| new | `Line/H1/Marginal.lean` | `mF`, `hQ`, Tonelli in `x₀`, symmetrisation, the `L¹` extension |
| new | `ForMathlib/MeasureTheory/Integral/MeanInequalities.lean`, `ForMathlib/MeasureTheory/Function/L1Space.lean` | §2.3, §2.5 |

Following AGENTS §7, renames go in their own commit, separate from the merges.

#### 5. Statements that may be worth changing (blueprint or main results; separate sign-off)

1. **`rX`* body.** Its body uses `hP`. A cleaner option is to delete `hP` altogether and write
   `rX ρ X u = N * ∑ j, ∫ t, hQ (fun x => X x ^ 2) j t u ∂ρ`. This is definitionally equal. It would also remove the
   definition `hP`, whose name clashes with the hypothesis name `hP` used in about 40 files.
2. **`integral_abs_mul_le`*.** It could simply *be* the general `MemLp` statement from §2.3. The current form
   (continuous on `Cube'`, `√(A·B)`) is a special case. Leave it as is unless the owner prefers the general statement.
3. **`SH_mul_le`** (not in the blueprint) has the weaker constant `2Z²+2Z'²+Z²`. Aligning it with `SHN_mul_le`'s
   `2(Z²+Z'²)` is free. It needs approval but no blueprint change.
4. **`intCLM_TXP`* and `integral_abs_rX_sub_le`*.** Keep their global bounds `hCX`. The bounds are still needed for
   integrability on `ρ.prod vol01`, so no change is recommended.

---

# IV. Lattice, Picone and small items


Read-only survey of the working tree at b556082 (plus its uncommitted changes). Nothing was edited
or built. "BP" means the name appears in `\lean{…}` in `blueprint/src/chapters/*.tex`, and "MR"
means it appears in `docs/MAIN_RESULTS.md`. Line numbers are those of the current files.

**Principle used throughout.** Wherever possible a merge only **moves an existing declaration
unchanged** (to a lower file or folder) and **re-proves the duplicate as a short corollary**. That
creates no new statement and changes none. Only items marked **[NEW]** need statement approval.

---

#### 1. Clone pairs

| # | Pair | What is duplicated | Relation | Merge? |
|---|---|---|---|---|
| 1 | `Box/Picone` ↔ `Box/PiconeEq` (134) | `picone_interior` (Picone:44–95) ≈ `picone_interior_eq` (PiconeEq:34–83); the whole body of `picone` (Picone:105–242) ≈ `picone_tendsto` (PiconeEq:94–222), line for line | `picone_interior` is the corollary "identity + R ≥ 0" of `picone_interior_eq`; `picone` is `picone_tendsto` + `picone_interior_eq` + `ge_of_tendsto` | **yes** |
| 2 | `GenericHK/ShortestPathSign` ↔ `PathSum/ResonantPoint` (71) | `exists_DExp_ne_of_Lval` (SPS:153–234) is a verbatim copy of `exists_DExp_ne` (RP:206–286); its docstring even says so. `Lval_ne_zero_of_shortestPathSigned` (SPS:74–149) has the same skeleton as `Lval_ne_zero` (RP:98–156) | `…_of_Lval` takes the conclusion of `Lval_ne_zero` as a hypothesis `hL`, so it is **strictly more general**. `Lval_ne_zero` is the special case `shortestPathSigned_of_common_sign` | **yes** |
| 3 | `GenericHK.lean` ↔ `GenericHK/ShortestPathSign` (20) | `exists_good_u_of_Lval` (SPS:238–279) is a verbatim copy of `exists_good_u` (GHK:135–175) | same `hL` generalisation | **yes** (with #2) |
| 4 | `Generic/SquarePlane` ↔ `HK/SquareWall` (33) | `square_wall_unit` (SP:494–552) is the proof of `square_wall` (SW:38–95) copied, with the witness recorded | `square_wall_unit` is **strictly stronger** | **yes** |
| 5 | `Generic/DensityDim/Gap` ↔ `HK/Gap` (19) | the `hsplit`, `hz`, `hWψ`, `hbound`, `hεW` blocks of `persist_gap` (Gap:116–141) repeat `persist_of_gap` (HK/Gap:87–125) | analogous: the same estimates feed two different conclusions | optional **[NEW]** helpers |
| 6 | `StrongPotential/PowerSums` ↔ `TopTable` (11) | the `hN` block inside `top_coeff_factor` (PS:207–222) is the proof of `top_coeff_eq_det` (TT:31–51) | identical (same statement as `hN`) | **yes** |
| 7 | `Fermions/FirstQuantization` ↔ `SecondQuantization` (11) | `antisym_expand` (FQ:47–80) and `slater_expand` (SQ:91–124) have the same proof | `slater_expand` is the special case `f = slater φ` (antisymmetric by `slater_perm`) | **yes** |
| 8 | `TDDFT/Counterexample` ↔ `TDDFT/Prop9General` (9) | the projection-on-`w` block of `ft_theorem2_counterexample` (CE:114–170) is repeated in `prop9_general` (P9:100–124). Also `library_statement_from_general` (P9:157–172) **restates `ft_theorem2_counterexample` verbatim** | `prop9_general` is more general (`a • ψsq`, any `u`) | **yes**: delete the restatement. A full fold is optional |
| 9 | `TDDFT/Existence` ↔ `TDDFT/Global` (6) | the Picard–Lindelöf set-up (radius `a`, bound `L`, `hslice`, `hlipt`, `IsPicardLindelof` record) in `exists_local` (Ex:194–270) and `exists_local_unif` (Gl:56–145) | analogous: one ball versus a uniform family of balls, with different radius bookkeeping | **no** (a helper would save about 25 lines but needs a 10-field statement) |
| 10 | `TDDFT/EnsemblePure` ↔ `TDDFT/KohnSham` (5) | the hypothesis block in the statements of `td_kohn_sham_ensemble_pure` and `td_kohn_sham` | analogous statements, different conclusions | **no** |
| 11 | `TDDFT/Frozen` ↔ `TDDFT/FrozenPair` (4) | `frozenPath_hasDerivAt` (Fr:62–83) ≈ `frozenPath₂_hasDerivAt` (FP:59–82). `frozenPath₂_zero_right` already identifies the two paths | `frozenPath` is the case `y = 0` | optional (small) |
| 12 | `QM/ManyBody/HartreeFock` ↔ `QuasiFreeMixed` (6) | "occupations of `0 ≤ γ ≤ 1` lie in `[0,1]`" (`hvv`, `hconj`, `hD`, `hD1`, `hb`): HF:314–339 in `lieb_variational`, QFM:216–242 in `quasiFree_isDensityMatrix` | identical | **yes** **[NEW]** (one lemma) |
| 13 | `SturmLiouville/Basic` ↔ `Solve` (4) | `lipschitz_field` (Basic:101–115) ≈ `lipschitz_field'` (Solve:26–38) | `lipschitz_field` = `lipschitz_field' (hB t ht)` (the pointwise bound is more general) | **yes** |

#### 2. Merges worth doing

#### M1. Picone (#1): about 170 lines saved, no new statements

- Move `picone_interior_eq` and `picone_tendsto` **unchanged** from `PiconeEq.lean` into
  `Picone.lean`, after `tendsto_zero_of_abs_le_mul`. `PiconeEq` keeps only `picone_eq`.
  `Picone`, `PiconeEq` and `Ground` keep their import order.
- `picone_interior` (BP, statement unchanged) becomes about 5 lines:
  ```lean
    have h := picone_interior_eq hW hψd hψ'd hpos hφ ha hab hb
    have : 0 ≤ ∫ x in a..b, (deriv φ x * ψ x - φ x * ψ' x) ^ 2 / ψ x ^ 2 :=
      intervalIntegral.integral_nonneg hab fun x _ => by positivity
    linarith
  ```
- `picone` (BP, statement unchanged) becomes about 8 lines:
  ```lean
    refine ge_of_tendsto (picone_tendsto hW hψd hψ'd h0 h1 hd0 hd1 hφ) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with a ha
    rw [← picone_interior_eq hW hψd hψ'd hpos hφ ha.1 (by linarith [ha.2]) (by linarith [ha.1])]
    exact intervalIntegral.integral_nonneg (by linarith [ha.2]) fun x _ => by positivity
  ```
- The module docstrings of both files need updating. BP `box.tex:96/137` still resolve, because
  the names are unchanged.

#### M2. Path sums and shortest-path signs (#2, #3): about 115 lines saved (+50 with M2b), no new statements

- **M2a.** Move `exists_DExp_ne_of_Lval` **unchanged** from `GenericHK/ShortestPathSign` to
  `PathSum/ResonantPoint`, just before `exists_DExp_ne`. Its proof uses only PathSum material
  (`exists_opt_fixing`, `rep_*`, `DExp_eventually_ne`, `ratOn_Lval`, `uline`). Then (BP, statement
  unchanged):
  ```lean
  theorem exists_DExp_ne … (hts : ∀ a b, G.Adj a b → 0 < s * t a b) (c y : Conf M N) : … :=
    exists_DExp_ne_of_Lval hG (fun us π a hπa hh => Lval_ne_zero hG hts us π a hπa hh) c y
  ```
  Move `exists_good_u_of_Lval` **unchanged** into `GenericHK.lean`, before `exists_good_u`. Then
  `exists_good_u … := exists_good_u_of_Lval hG (fun us π a h hh => Lval_ne_zero hG hts us π a h hh) c R hR0`.
  Delete the two copies in `ShortestPathSign` and the "verbatim copy, keep in sync" remark.
- **M2b (optional).** Move `ShortestPathSigned`, `ShortestPathSigned.ne_zero`,
  `Lval_ne_zero_of_shortestPathSigned` and `shortestPathSigned_of_common_sign` **unchanged** down
  to `PathSum/ResonantPoint`. They need only `Λ`, `Lval`, `exists_pred` and `SimpleGraph.dist`,
  and nothing from `SignGauge`. Then `Lval_ne_zero` (BP) is
  `Lval_ne_zero_of_shortestPathSigned hG (shortestPathSigned_of_common_sign hts) us π a hπa hhigh`.
  The cost is that the definition of the class moves out of the `GenericHK` folder. The blueprint
  places it in `main_theorem.tex`, which does not matter to `checkdecls`.
- After M2a, `exists_good_u` and `exists_DExp_ne` are one-liners. `Spin/Resolved` and
  `GenericHK.lean` keep calling them unchanged.

#### M3. Square wall (#4): about 50 lines saved, no new statements

Move `square_wall_unit` **unchanged** from `Generic/SquarePlane` to `HK/SquareWall`. It uses only
`Qsq`, `qf_Qsq`, `dot_Qsq`, `unique_of_gap` and `persist_of_gap`, which are all in HK. Then
`square_wall` (BP, statement unchanged):
```lean
  obtain ⟨w, hw, h⟩ := square_wall_unit hv hψ hN hg hgap
  exact ⟨w, by rcases hw with rfl | rfl <;> norm_num, h⟩
```

#### M4. Gap estimates (#5): about 20 lines saved, **[NEW]** (two helpers in `HK/Gap`, optional)

```lean
/-- The energy along a potential direction, split around a constant `κ`. -/
lemma qf_hamN_add_smul (H0 : Matrix C C ℝ) (n : V → C → ℝ) (v w : V → ℝ) (ε κ : ℝ) (φ : C → ℝ) :
    qf (hamN H0 n (v + ε • w)) φ =
      qf (hamN H0 n v) φ + ε * (κ * (φ ⬝ᵥ φ) + ∑ c, ((∑ i, w i * n i c) - κ) * φ c ^ 2)

/-- A weight bounded by `m` gives a quadratic form bounded by `m ‖χ‖²`. -/
lemma abs_sum_sub_mul_sq_le {W : C → ℝ} {κ m : ℝ} (hm : ∀ c, |W c - κ| ≤ m) (χ : C → ℝ) :
    |∑ c, (W c - κ) * χ c ^ 2| ≤ m * (χ ⬝ᵥ χ)
```
`persist_of_gap` and `persist_gap` then use both helpers. The saving is modest, so this is
optional.

**Flag (statement change, not proposed):** `HasGap` (BP) is definitionally the `hgap` hypothesis
of `unique_of_gap`, `persist_of_gap` and `square_wall*` (all BP). Moving `HasGap` to `HK/Gap` and
writing `hgap : HasGap (hamN H0 n v) ψ g` in those statements would read better. Call sites would
be unaffected (by `rfl`), but the statements are blueprint-referenced, so this is the owner's call.

#### M5. Top coefficients (#6): about 17 lines saved, no new statements

Move `top_coeff_eq_det` **unchanged** from `TopTable` to `PowerSums`, before `top_coeff_factor`.
Inside `top_coeff_factor`, replace the `hN` block with `top_coeff_eq_det hL hc w ord`. Both names
are BP and both statements are unchanged.

#### M6. Antisymmetric expansion (#7): about 28 lines saved, no new statements

Move `Antisym`, `antisym_zero_of_not_injective` and `antisym_expand` **unchanged** from
`FirstQuantization` to `SecondQuantization`, after `amp_of_not_mem`. They use only `amp`, `τs`,
`exists_perm_of_injective`, `amp_self`, `slater_perm` and `amp_of_not_mem`. Then (BP, statement
unchanged):
```lean
theorem slater_expand (φ) (τ) : slater φ τ = ∑ s, amp s τ * slaterC φ s :=
  antisym_expand (fun τ σ => slater_perm φ τ σ) τ
```
This relies on `slaterC φ s` unfolding to `slater φ (τs s)` by `rfl`. Optionally,
`slater_of_not_injective` becomes `antisym_zero_of_not_injective (slater_perm φ) h`.

#### M7. Prop. 9 (#8): about 25 lines saved, no new statements

Delete `library_statement_from_general` (P9:157–172) and `prop9_library_case` (P9:150–155). They
are not in BP or MR and have no callers. The first is a second copy of `ft_theorem2_counterexample`
(MR). Optional further step: move `prop9_general` and its helpers into `Counterexample` and derive
`ft_theorem2_counterexample` from it (−45 lines). That requires importing `Generic.SquarePlane`
for `isGroundState_smul`, or first moving `isGroundState_smul` down to `HK/Basic`. Not
recommended now, because it touches an MR proof.

#### M8. Frozen path (#11, optional): about 20 lines saved, no new statements

Move `frozenPath₂`, `frozenPath₂_zero_right`, `frozenPath₂_zero` and `frozenPath₂_hasDerivAt`
**unchanged** into `Frozen.lean`. Then `frozenPath_hasDerivAt` (BP, statement unchanged) is
```lean
  by simpa [frozenPath₂_zero_right] using
    frozenPath₂_hasDerivAt hx (by simp) (fun c h => hν c (by simpa using h)) hv t0 t
```
`tdens_frozenPath` can be derived the same way from `tdens_frozenPath₂`.

#### M9. Occupations in [0,1] (#12): about 15 lines saved, **[NEW]**

In `QM/ManyBody/QuasiFreeMixed`, before `quasiFree_isDensityMatrix`, using the existing `qfU`
proof:
```lean
/-- The eigenvalues (occupations) of `0 ≤ γ ≤ 1` lie in `[0, 1]`. -/
lemma eigenvalues_mem_Icc {γ : Matrix (Fin M) (Fin M) ℂ} (h0 : γ.PosSemidef)
    (h1 : (1 - γ).PosSemidef) (k : Fin M) :
    0 ≤ h0.1.eigenvalues k ∧ h0.1.eigenvalues k ≤ 1
```
Mathlib has `PosSemidef.eigenvalues_nonneg` but no upper bound. The statement is pure linear
algebra and could later go to `ForMathlib` as `Matrix.PosSemidef.eigenvalues_le_one`, with a proof
via `eigenvectorUnitary`.

#### M10. Sturm–Liouville (#13): about 13 lines saved, no new statements

Move `lipschitz_field'` **unchanged** to `SturmLiouville/Basic`. Then `lipschitz_field` (BP) is
`lipschitz_field' (hB t ht)`. Both names are BP, so both stay.

**Not merged:** #9 and #10. They are structural parallels, and a shared helper would cost more in
statements than it saves.

#### 3. Aliases

Only the last entry is a real alias. All the others are **composites**: a generic construction
applied to specific arguments, carrying a DFT meaning. Every one of them is BP.

| Name | Definition | Call sites (occurrences / files) | Verdict |
|---|---|---|---|
| `DFT.Egs` (KohnSham/Duality:37) | `gsEnergy (hamN H0 n v)`: E as a function of `v`, the object of the Lieb duality | 28 / 6 | **keep** (BP; physics name for the concave function of `v`) |
| `DFT.mopt` (PathSum/Assignment:36) | `Mopt G c (τs y)`: the restriction of `Mopt` to configurations | 33 / 7 | **keep** (BP). The names differ only in capitalisation, which is opaque, but a rename would be cosmetic (§5) |
| `DFT.slaterMat` (KohnSham/Aufbau:40) | `fun s S => slaterSub φ S s`: transposed packaging of `slaterSub` as a `Matrix` | 9 / 2 | **keep** (BP). It could be inlined as `(of (slaterSub φ))ᵀ`, but that is not worth the blueprint edit |
| `DFT.slaterC` (Fermions/SecondQuantization:44) | `slater φ (τs s)`: a Slater determinant as a vector on `Conf` | 9 / 3 | **keep** (BP; used in `slater_expand`, `gamma_slater`, CauchyBinet) |
| `DFT.tdens` (TDDFT/Dynamics:51) | `Qf (Nmat n i) ψ`: the TD density of a complex state | 107 / 13 | **keep**: it is in the statement of `ft_theorem2_counterexample` (MR) |
| `DFT.Scope.densPure` | `fun i => expv (S.B i) ψ`: the density map, a vector of expectation values | 49 / 14 | **keep** (BP; `expv` is the scalar functional, `densPure` the map onto `ℝ^m`) |
| `DFT.Scope.dens` | `fun i => trv (S.B i) Γ` | 28 / 11 | **keep** (same reason) |
| `SturmLiouville.tfield` (Solve:150) | `field W t (clamp R y)`: the clamped field | 13 / 1 | **keep** (BP; a genuine construction) |
| `DFT.hamN_H0F_eq_hamR` (RDMFT/Basic:103) | proof `:= hamN_H0F …`; the statement is `hamN_H0F` with `hamR W h = Γ h + W` folded | **0 / 0** (docstring only) | **genuine alias**, not BP or MR: **remove**, and in the RDMFT/Basic docstring cite "`hamN_H0F`, with `hamR W h = Γ h + W`" |

#### 4. HubbardCertificates

All duplicates have one of three causes, none of them a bug:

1. **`H⁰P = P`.** `HPSD0 = PSD`, `HPTD0 = PTD`, `HPSTr0 = PSTr`, `HPTTr0 = PTTr`. The generator
   emits `def HP{name}{pre}0 := mat(HP[0])` with `HP[0] = P` (`gen_hubbard_sym_lean.py:157–160`).
2. **Spin-flip symmetry** `(a,b) ↦ (b,a)` (index `a*M+b`). The singlet projector satisfies
   `P_S e_{ab} = P_S e_{ba}`, so the Krylov certificates of swapped configurations coincide:
   - dimer: `KSD1 = KSD2` (01 and 10);
   - triangle: `KSTr1 = KSTr3` (01 and 10), `KSTr2 = KSTr6` (02 and 20), `KSTr5 = KSTr7` (12 and 21).

   In the triplet sector `P_T e_{ab} = −P_T e_{ba}`, so those certificates are negatives of each
   other, not equal (`KTD2 = −KTD1`, `KTTr3 = −KTTr1`, …).
3. **Unused fillers.** For configurations with `P c c = 0` the generator writes
   `mats.get(c, sp.zeros(d, d))` (line 172). This gives `KTD0 = KTD3 = 0` (doubly occupied
   configurations in the triplet) and `KTTr0 = KTTr4 = KTTr8 = 0`. These entries are never used,
   because `fin_cases c <;> simp [P] at hc` closes those cases.

**Generator change: simple (about 15 lines of Python), no Lean statement changes.**
- Emit `lemma hp{n}{p}0 : H{p} ^ 0 * P{n}{p} = P{n}{p}` with proof `by rw [pow_zero, Matrix.one_mul]`,
  and use `P{n}{p}` as the first entry of the `hp{n}{p}` vector and the simp lists. This drops the
  4 `HP…0` defs.
- In the `K` loop, keep a `dict` from matrix to the first name emitted. For a repeat, reuse that
  name in the `![…]` vector instead of emitting a new `def`. For `P c c = 0`, put `0` in the
  vector.
- The generated file must be regenerated in the same commit, because `check_generated.sh` is
  enforcing. The proofs are unchanged in form; only the simp lists get shorter.
- Saving: 12 defs, about 24 Lean lines, several of them long 9×9 literals. The risk is low:
  `simp` unfolds `![…, KSTr1, …]` exactly as before. To be safe, check the `hamN_v`/`kry`
  heartbeat budgets after regenerating.

#### 5. Totals and risks

| Item | Lines saved | Needs approval |
|---|---|---|
| M1 Picone | ~170 | no (moves + reproofs) |
| M2a (+M2b) paths | ~115 (+50) | no |
| M3 square wall | ~50 | no |
| M4 gap helpers | ~20 | **yes** (2 lemmas) |
| M5 top coeff | ~17 | no |
| M6 antisym | ~28 | no |
| M7 Prop. 9 duplicate | ~25 | no (deletion) |
| M8 frozen | ~20 | no |
| M9 occupations | ~15 | **yes** (1 lemma) |
| M10 SL Lipschitz | ~13 | no |
| alias `hamN_H0F_eq_hamR` | ~5 | no (deletion) |
| Hubbard generator | ~24 (generated) | no |
| **Total** | **~500 (≈550 with M2b)** | 3 new statements |

**Risks**
- **Layering.** Every move goes downward: TopTable→PowerSums, PiconeEq→Picone and
  FrozenPair→Frozen are within a folder, and GenericHK→PathSum, Generic→HK and Solve→Basic are
  allowed directions. No new upward import is introduced. Run `check_layers.py` and
  `lake exe shake`; some files may lose imports.
- **Blueprint.** No BP or MR statement changes. Names that move keep their names, so `checkdecls`
  is unaffected. The `\uses` graph is unchanged. Module docstrings in the files losing
  declarations need updating, including the "verbatim copy" notes in `ShortestPathSign`.
- **Proof fragility.** The new one-liners rely on defeq unfolding (`slaterC`, `HasGap`-style
  hypotheses, `frozenPath₂_zero_right`). If an `rfl`/`simpa` step fails, it needs a one-line
  `show`/`unfold`.
- **The hygiene "duplicate names" check** is unaffected, because nothing is renamed.
- **Concurrent edits.** The git status shows uncommitted changes in `ShortestPathSign`,
  `CubeTrace`, `SturmLiouville/Basic`, `Box/*` and `Spin/Field`. Check `docs/LOCKS.md` and
  coordinate before touching M1, M2 and M10.

---


---

# I-B1 F13 draft: the Young chamber state for any test class (approved 2026-11-28)

Paths relative to `DFT/Continuum/Line/`. Today `HK/YoungGS.lean` (Dirichlet, any `a`) and
`Neumann/Young.lean` (Neumann, `a = n + 1`, 289 lines) prove the same chain twice. The only
wall-specific input is the chamber restriction (`isWD_RY` for `DomWS (ymix a)`, `isWDN_RY` for
fermionic `DomN`); everything else uses only `IsWDT` lemmas that already exist (`isWDT_sumY`,
`IsWDT.abs`, `IsWDT.comp_pm`, `IsWDT.unique`, `isWDT_pairs_of_bound`).

## F13a. Generic state space and kinetic energy (`H1/Test.lean`)

```lean
/-- `L²` functions with all `𝒯`-weak first derivatives. -/
def H1T (𝒯 : TestFam n) (Φ : Cfg n → ℝ) : Prop := MemLp Φ 2 (μN n) ∧ ∀ k, ∃ G, IsWDT 𝒯 k Φ G

/-- `H1T` states of symmetry type `s` (as a submodule). -/
def DomTS (𝒯 : TestFam n) (s : Sine.SymT n) : Submodule ℝ (Cfg n → ℝ)
  -- carrier := {Φ | MemLp Φ 2 (μN n) ∧ (∀ k, ∃ G, IsWDT 𝒯 k Φ G) ∧
  --              ∀ σ, s.G σ → ∀ᵐ x ∂μN n, Φ (pm σ x) = s.χ σ * Φ x}

noncomputable def kinT (𝒯 : TestFam n) (Φ : Cfg n → ℝ) : ℝ :=
  ∑ k, ∫ x, dWT 𝒯 k Φ x * dWT 𝒯 k Φ x ∂μN n

lemma h1T_of_mem {s} {Φ} (h : Φ ∈ DomTS 𝒯 s) : H1T 𝒯 Φ
```

Then (as in B1, statements of existing names unchanged, proofs `rfl`/`Iff.rfl`):
`H1W = H1T (TestFam.all n)`, `H1NW = H1T (TestFam.face n)`, `DomWS s = DomTS (TestFam.all n) s`,
`DomNS s = DomTS (TestFam.face n) s`, `kinW = kinT (TestFam.all n)`, `kinN = kinT (TestFam.face n)`.
The two hand-written `Submodule` proofs (`DomWS`, `DomNS`) become one.

## F13b. The chamber state over `𝒯` (`HK/YoungGS.lean`)

```lean
noncomputable def DuYT (𝒯 : TestFam n) (a : ℕ) (Ψ : Cfg n → ℝ) (l : Fin (n + 1)) (x : Cfg n) : ℝ :=
  Real.sign ((RY a n).indicator Ψ x) * dWT 𝒯 l ((RY a n).indicator Ψ) x
noncomputable def DPhiYT  (𝒯) (a) (Ψ) (k) : Cfg n → ℝ := sumY a sgn fun σ => DuYT 𝒯 a Ψ (σ⁻¹ k)
noncomputable def DPhiBYT (𝒯) (a) (Ψ) (k) : Cfg n → ℝ := sumY a (fun _ => 1) fun σ => DuYT 𝒯 a Ψ (σ⁻¹ k)

section
variable {𝒯 : TestFam n} {Ψ : Cfg n → ℝ} (hΨ : Ψ ∈ DomTS 𝒯 (ymix a))
  (hR : ∀ k, IsWDT 𝒯 k ((RY a n).indicator Ψ) ((RY a n).indicator (dWT 𝒯 k Ψ)))

theorem PhiY_memT : PhiY a Ψ ∈ DomTS 𝒯 (ymix a)
lemma h1T_PhiBY : H1T 𝒯 (PhiBY a Ψ)
lemma isWDT_PhiBY (k) : IsWDT 𝒯 k (PhiBY a Ψ) (DPhiBYT 𝒯 a Ψ k)
theorem abs_PhiY : ∀ᵐ x ∂μN n, |PhiY a Ψ x| = |Ψ x|            -- needs only the symmetry
theorem PhiBY_ae_eq_abs : ∀ᵐ x ∂μN n, PhiBY a Ψ x = |Ψ x|        -- needs only the symmetry
theorem abs_DPhiYT_le (k) : ∀ᵐ x ∂μN n, |DPhiYT 𝒯 a Ψ k x| ≤ |dWT 𝒯 k Ψ x|
theorem kinT_PhiY_le : kinT 𝒯 (PhiY a Ψ) ≤ kinT 𝒯 Ψ
end

-- test functions
variable {φ} (hφ : H1T 𝒯 φ) (hφs : ∀ σ, YG a σ → ∀ x, φ (pm σ x) = φ x)
  (hL : ∀ p ∈ pY a n, ∃ L, 0 ≤ L ∧ ∀ᵐ x ∂μN n, |φ x| ≤ L * |x p.2 - x p.1|)
lemma isWDT_RY_of_bound (k) : IsWDT 𝒯 k ((RY a n).indicator φ) ((RY a n).indicator (dWT 𝒯 k φ))
theorem phiY_memT : phiY a φ ∈ DomTS 𝒯 (ymix a)
lemma dWT_phiY_ae (k) : ∀ᵐ x ∂μN n, dWT 𝒯 k (phiY a φ) x = sgnY a x * dWT 𝒯 k φ x
```

`DuY a Ψ := DuYT (TestFam.all n) a Ψ`, `DuYN Ψ := DuYT (TestFam.face n) (n + 1) Ψ` (same for
`DPhiY`/`DPhiYN`, `DPhiBY`/`DPhiBYN`, `DphiY`/`DphiYN`), each by `rfl`. The existing names
(`PhiY_mem`, `kinW_PhiY_le`, `phiY_mem`, `dW_phiY_ae`, `PhiY_memN`, `PhiBY_memN`, `abs_PhiYN`,
`PhiBY_ae_eq_absN`, `abs_DPhiYN_le`, `kinN_PhiY_le`, `phiY_memN`, `dWN_phiY_ae`, …) keep their
statements and become one-line instances (`hR` discharged by `isWD_RY` resp. `isWDN_RY`;
`PhiBY_memN` adds bosonic symmetry from `PhiBY_pm` and `YG_all`). Copies with no blueprint
entry and no users after the move (`sorted_YN`, `ae_abs_pmYN`, `ae_abs_dWN_pmY`, `ae_abs_DuYN_pm`,
`isWDN_sumY`, `ae_dWN_pm_symY`, `PhiY_sgnYN`, `abs_PhiYN`, `PhiBY_ae_eq_absN` if unused) are deleted.
The ground-state theorems (`isGS_PhiY`, `isGSNH_PhiY`, `eq_PhiBY`, `eq_PhiBY_H`) stay
separate (different settings) but use the generic lemmas.

Estimate: `Neumann/Young.lean` 289 → ≈100 lines; the two `Submodule` definitions merge (≈20 lines).
