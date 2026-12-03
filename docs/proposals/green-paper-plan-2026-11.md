# Paper plan: representability of the one-body Green's function (2026-11-30)

Brief for the article agent. This file says what the paper claims, in what order, and where each result lives
(statement, proof, numerics). The technical source of truth is
the Green's-function proposal, deleted after completion and read with
`git show d152c4d:docs/proposals/green-representability-2026-11.md` (cited below as "proposal §…"), the Lean files in `QM/Green/`, the
blueprint chapter `blueprint/src/chapters/qm_green.tex`, and the scripts in `numerics/green/green_*.py`.
State a result in the paper only as it appears in those sources. Do not strengthen hypotheses away.

## 0. Thesis and framing

**One claim organizes the paper:** at fixed interaction, the one-body Green's function is a Hohenberg–Kohn variable,
and its V-representable set is small and testable. The multiple solutions of the Dyson/Hedin equations and the
failures of approximate self-energies are then consequences of this claim. Do not present them as a catalogue of
separate results.

- **The gap in the literature.** Kozik–Ferrero–Georges (KFG), Berger/Reining/Tandetzky and Tarantino et al. ask
  "which branch of Σ[G]?". Tarantino et al. write that "the conditions to be imposed on the search of G in order to
  restrict it to the physical ones are not known in the general case". Berger et al. call finding constraints on the
  physical solution "a major challenge". Nobody asks which G can occur at all.
- **Our answer, in three parts:**
  1. the N- and V-representable sets;
  2. on the V-representable set, G determines h, so Σ[G] has one value;
  3. the spurious branches and the approximate G lie outside that set.
- **Lean.** Every theorem is machine-checked in Lean 4 (with Mathlib). Say this in one paragraph of the
  introduction and in an appendix table. It is a strength, not the selling point.

**Audience.** Many-body theory and Green's-function methods: GW, DMFT, diagrammatic Monte Carlo, RDMFT. Write for
physicists. Formulas should use physics notation. Lean names belong only in the appendix table.

**Working title.** *Which Green's functions are physical? N- and V-representability of the one-body Green's function.*

**Venue.** Plan one long paper (PRB or PRX). If a letter is wanted later, its core is §4 + §5: the G-HK theorem at
fixed V (Mermin version), and why the KFG branches are unphysical.

## 1. Introduction

- **Hook.** Self-consistent Dyson/Hedin equations have several solutions, and the skeleton series can converge to the
  wrong one. Cite:
  - KFG, PRL 114, 156402 (2015);
  - Rossi & Werner, J. Phys. A 48, 485202 (2015);
  - Van Houcke et al., SciPost Phys. 16, 133 (2024);
  - Vučičević et al., PRB 97, 125141 (2018);
  - the one-point models: Lani et al., NJP 14, 013056 (2012); Berger et al., NJP 16, 113025 (2014); Tandetzky et al.,
    PRB 92, 115125 (2015);
  - the Hubbard atom: Tarantino et al., PRB 96, 045124 (2017).
- **The missing constraint is representability.** Contrast with RDMFT, where N-representability conditions are
  standard, and with DFT, where v-representability is.
- **Closest rigorous work.** Lin & Lindsey, PNAS 115, 2282 (2018) and ARMA (2021), construct the Luttinger–Ward
  functional for *bosonic* Gibbs measures. Our thermal result is the fermionic, finite-Fock-space analogue of their
  one-to-one part. It gives no variational principle and does not characterize the image. Proposal §5h has the
  details; do not overstate the comparison.
- **Summary of results.** One sentence per main section below.

## 2. Setting and definitions

Source: proposal §2–§3 and `QM/Green/Lehmann.lean`, `Representability.lean`, `FixedInteraction.lean`.

- **System.** M fermionic modes (spin-orbitals), Fock space, and H = h + V. Here h is one-body Hermitian and V is
  two-body, fixed. H is number-conserving.
- **Green's function.** The retarded G(z) for Im z > 0, in Lehmann form G(z) = Σ_k W_k/(z − ω_k), with W_k ⪰ 0 and
  Σ W_k = 1.
- **The three nested sets.**
  - Herglotz functions.
  - **N-representable:** G comes from an N-particle eigenstate, or an ensemble of eigenstates, of *some*
    number-conserving H.
  - **V-representable:** G comes from a ground-state ensemble of h + V, with V *fixed* and some Hermitian h. The
    thermal version uses the grand-canonical Gibbs state of h + V at fixed β and μ.
- **Notation.**
  - The first moment M₁[G] = lim_{η→∞} iη(iηG(iη) − 1).
  - γ, the one-body reduced density matrix.
  - Σ_HF[γ], the Hartree–Fock self-energy of V.
  - The second moment Σ₂ = M₂ − M₁².
  - The self-energy Σ[G] = (z − h) − G⁻¹, and its high-frequency limit.

## 3. N-representability: necessary conditions, and where they stop

Source: proposal §4 (O, C2, N, T) and §5b.

1. **General necessary conditions.**
   - S1: G is invertible.
   - S2: −Im Σ ⪰ 0 (Herglotz), proved via the Kadison–Schwarz inequality.
   - S3: Σ → Σ_HF[γ] at high frequency, equivalently M₁ = h + Σ_HF[γ].
   - N1: the hole weights add up to γᵀ and the particle weights to 1 − γᵀ.
   - N2: pole counting.
   - D.1: Σ₂ ⪰ 0, with Σ₂ a function of (V, γ, Γ) only (proposal §5c.D).
2. **One mode (O3).** Representability alone forces G = G₀. Since n² = n, one mode has no interaction. This is
   Miguel's original observation and the cleanest opening example. It explains the λ = 1 result of Berger et al. by
   the Pauli principle. It also places their λ = ½ solutions, and every GW root at v > 0, outside the representable
   set.
3. **Two modes, complete answer (R5.1).** G is N-representable with N = 1 iff:
   - its poles pair up with a common sum a_k + b_k = E₁₂ − E_∅;
   - its residues are rank-one projectors of a single orthonormal basis, with complementary ensemble weights.

   This is the first complete characterization.
4. **The generic conditions are not sufficient (R5.2).** G = ¼ Σ_{x∈{0,1,2,10}} (z − x)⁻¹ · 1 satisfies every
   generic condition but is not N-representable.
5. **Dynamics needs mixing or size.** On two modes a pure state has a static Σ (T2b, R3.1). The first dynamical Σ
   appears for ensembles: the Hubbard atom, T3. The Hubbard dimer is the smallest pure-state model with a dynamical Σ
   (R4.3); it appears again in §6.

## 4. Fixed interaction: Hohenberg–Kohn theorems for G (core of the paper)

Source: proposal §5c (B, C), §5e, §5f, §5g.

1. **Inversion formula (B.1).** h = M₁[G] − Σ_HF[γ], for every eigenstate or eigenstate ensemble (not only ground
   states) and every V. So everything reduces to the question "does G determine γ?". The pair (G, γ) always
   determines h (B.2). No ground-state or genericity assumption is needed, unlike density HK on a lattice, which
   fails.
2. **For excited states γ is genuine extra information (B.3).** Two modes with h = diag(0, A) and h' = diag(U, A − U)
   give the same G but different γ.
3. **T = 0.**
   - **C.1 (gap theorem).** If both ensembles have a strict chemical-potential gap E_{N+1} + E_{N−1} > 2E_N, then G
     determines γ and h. Proof idea: γᵀ is the sum of the residues below μ; a positive semidefinite sum with trace 0
     vanishes.
   - **Repulsion does not imply a gap.** The 4-site Hubbard ring at N = 3 and 0 < U ≲ 4.6 has a negative gap (pair
     binding; White et al. 1992). So the gap hypothesis is genuinely needed.
   - **Beyond the gap (U.1–U.3).**
     - In a pole-separated ensemble, the hole set determines γ and h.
     - There are at most 2^{|poles|} candidate h.
     - Uniqueness holds if the hole sets are nested, or if only one subset of the poles has residue trace N.
   - **HK inequality (U.5).** It needs no pole separation. With a strictly unique ground state it gives uniqueness
     whenever Re pairForm(V, η, η) ≤ 0.
   - **Two modes, U ≥ 0 (U.6).** Uniqueness holds against *every* competitor. The U < 0 counterexample of T2 is
     exactly where U det η > 0.
   - **Σ₂ sharpening (U.7).** For on-site Hubbard interactions, diag Σ₂ = U² n_σ̄(1 − n_σ̄). So equal G forces n' = n
     or n' = 1 − n, orbital by orbital.
4. **T > 0: Mermin-type theorem (B4.9, B4.10).**
   - **Fluctuation–dissipation.** In a grand-canonical Gibbs state, the pole at ω carries the hole fraction
     f(ω) = 1/(e^{β(ω−μ)} + 1), so γᵀ = Σ_ω f(ω) Res_ω G (detailed balance).
   - **B4.9.** At fixed β and μ, G determines γ, for any two Hamiltonians.
   - **B4.10.** At fixed V, β and μ, the thermal G determines h. No gap, no unique ground state and no condition on
     the sign of U are needed.
   - **Consequence.** Σ[G] has one value on the thermal V-representable set (`selfEnergy_eq_of_isThermalVRepBy`). The
     gap of C.1 and the U < 0 non-injectivity are zero-temperature artifacts.
   - **β and μ are not determined by G.** At V = 0, G = (z − h)⁻¹ for every β and μ.
5. **Local G with fixed hopping (L.1–L.3).** For any density-density interaction (on-site and extended Hubbard,
   lattice Coulomb), the diagonal G_aa determines all on-site energies h_aa, and so determines h when the hopping is
   fixed. This holds at T > 0, and at T = 0 under a gap.
   - Connect to DMFT and spectral-density-functional theory.
   - Contrast with lattice density-HK, which fails.
   - Not covered: exchange or pair-hopping terms, and characterizing which local G occur, which is the DMFT
     representability question proper. Say this explicitly.

## 5. Spurious branches

Source: proposal §5a (R1), §5c.A (A.1–A.3′), §5g consequence 2, §5h.

1. **Hubbard atom at half filling (R1.1–R1.5).**
   - The correlation self-energy satisfies Σ_c² + Σ_c G⁻¹ = a² · 1, with two roots: the physical a²/w and the
     spurious −w.
   - The spurious Σ' is Herglotz (R1.3), so S2 does not exclude it.
   - Σ' has no high-frequency limit, so it violates S3.
   - Its G₀' = 1/a + 1/(z − ε − U) is not the free G of any Hermitian h' (R1.4).
   - On the imaginary axis the principal-branch closed form switches from the physical root to the spurious one at
     η = U/2 (R1.5). This is KFG at T = 0.
2. **The same story through the main theorem.**
   - KFG (p. 4) note that G₀ → G is invertible when G₀⁻¹ = iωₙ + μ − t, citing Potthoff, EPJB 32, 429 (2003).
   - Their unphysical G₀ carries a frequency-dependent hybridization Δ(iωₙ).
   - B4.10 is a rigorous finite-dimensional version of that invertibility, for any V. It places the KFG branch
     outside the V-representable domain of Σ[G].
3. **Explicit V-representable sets on two modes (A.1, A.3′).**
   - The full set at fixed U.
   - A pure two-pole G is V-representable at U iff |a − b| ≥ U.
   - A G with three or four poles is N-representable but V-representable for no U.
   - G determines |U| but not U.
   - Use the corrected A.3′, not A.3, which is false.
4. **Uniqueness of the self-consistent Dyson equation on the representable set (T4, `hubbard_dyson_unique`).** This is
   Tarantino et al.'s statement made precise for two modes.

## 6. Approximations under the representability lens (numerics)

Sources: `numerics/green/green_hubbard_dimer.py`, `green_dimer_selfconsistent.py`, `gw_hubbard_atom.py`,
`green_ring_thermal.py` (findings in its docstring), `green_uniqueness.py`, `green_fixed_w_gap.py`; proposal §5d and
§5g consequence 5.

1. **Hubbard dimer (R4) as the analytic benchmark.**
   - Exact G and Σ in the bonding/antibonding basis.
   - Σ(z) = U/2 + (U²/4)/(z − (U/2 ± 3t)): the poles of Σ are not excitation energies.
   - The gap is c − 2|t| > 0 for every U, so C.1 applies.
2. **Hubbard rings at finite T.** L = 4 and L = 6; β = 5 and 10; with and without on-site disorder. Compare HF, second
   Born (2B), GW and T-matrix, both one-shot and self-consistent.
   - **The round-trip test.** At T > 0, B.1 and B4.10 give a complete test of V-representability:
     G → h_rec = M₁ − Σ_HF[γ[G]] → G_exact[h_rec], with γ[G] = Σ f(ω) Res G.
   - **Self-consistency.** For a self-consistent Φ-derivable scheme h_rec = h exactly. So its G is V-representable
     **only if it is exact**, and its round-trip defect equals its error.
   - **Results at L = 4.**
     - Every approximation is Herglotz, and none is V-representable.
     - The round-trip defect is 0.15–0.94.
     - The distance to the *whole* V-representable set (least-squares fit over h') is 0.015–0.55, and the nearest
       representable G belongs to an h' far from h.
     - The local test (fixed hopping) gives the same picture.
     - One-shot 2B is closest to both the exact and the representable set; self-consistency moves every scheme away
       from both. HF is worst.
   - **Results at L = 6 (round trip only).** The ordering is the same, with errors 5–10× smaller (0.007–0.21). The
     4-site ring at half filling is a special case (degenerate HF levels at the Fermi level).
   - **Message.** Self-consistency buys B.1 but not representability. The natural next step is to impose
     representability during self-consistency, as in RDMFT.
3. **Optional: the non-convex ring at T = 0 (U.4, U.8).**
   - Particle and hole poles interleave, and the C.1 cut fails.
   - Among the 16 alternative hole sets with trace N, all pass 0 ⪯ γ' ⪯ 1, but none passes the Σ₂ condition.
   - This illustrates why T > 0 needs no cut.

## 7. Discussion and open problems

- **Uniqueness without a gap at T = 0 (C.2, mixed-pole competitors).**
  - Numerically, no counterexample was found: the Jacobian has full rank (64/64), and a global search found no h' ≠ h.
  - The global search is weak evidence (the landscape is rugged).
  - No proof exists.
- **Sufficient conditions beyond two modes.** C7 remains open in general.
- **The T → 0 limit (B4.3) is done** (`tendsto_greenEns_gibbsWeight`, `tendsto_greenEns_canonWeight`): the thermal G
  tends to the G of the equal-weight ground ensemble. It links the halves of §4 for the forward map; whether the
  inverse map (B4.10) has a T → 0 limit that recovers C.1 is open.
- **Stability.** The inversion is ill-conditioned when residues are small. A quantitative version of B4.10 is open.
- **Extended systems and the thermodynamic limit.**
- **The integral (Euclidean) formulation.** Integration contours, and representability as a positive measure (R6).

## Appendices

- **A. Proofs.** Write them in physics style: the thermal Lehmann form, residue uniqueness, the gap cut, the HK
  inequality and the second-moment structure.
- **B. Lean correspondence table.** Columns: statement, Lean declaration, file. Add the commit hash of the paper
  version; the work is merged into `main` (2026-11-30). All names below were checked against the source on 2026-11-30. Main entries:

  | Result | Lean | File |
  |---|---|---|
  | O3 one mode ⇒ free | `isNRepGreen_one_mode`, `isVRepGreen_one_mode` | `OneMode.lean` |
  | S1, S2 Herglotz | `isUnit_greenEns`, `posSemidef_neg_imPart_selfEnergy_ens` | `SelfEnergy.lean` |
  | S3 HF limit | `tendsto_selfEnergy` | `HighFrequency.lean` |
  | D.1 Σ₂ ⪰ 0, Σ₂ = K_V[γ,Γ] − Σ_HF² | `posSemidef_sigma2`, `sigma2_eq_kV` | `SecondMoment.lean` |
  | T2 HK for two modes | `hubH_green_injective` | `TwoMode.lean` |
  | T3 Hubbard-atom Σ, static iff pure | `selfEnergy_hubH_eps`, `selfEnergy_hubH_eps_static_iff` | `TwoMode.lean` |
  | T4 Dyson uniqueness | `hubbard_dyson_unique` | `TwoMode.lean` |
  | R1 branches | `skeleton_relation`, `skeleton_roots`, `posDef_neg_imPart_spurious`, `not_tendsto_spurious`, `spurious_G0_not_free`, `closedForm_of_le`, `closedForm_of_lt` | `Branches.lean` |
  | R5.1, R5.2 two-mode N-rep | `isNRepGreen_two_mode_one_iff`, `quarterG_lehmann_not_isNRepGreen` | `TwoModeComplete.lean` |
  | A.4, N = 0 and N = M (any M) | `isNRepGreen_zero_iff`, `isNRepGreen_full_iff` | `Vacuum.lean` |
  | A.1, A.3′ two-mode V-rep | `isVRepGreen_hubbard_iff`, `isVRepGreen_pure_iff`, `not_isVRepGreen_of_three_poles`, `isVRepGreen_deg_iff` | `TwoModeFixedU.lean` |
  | B.1, B.2 | `eq_of_hasFirstMoment`, `eq_of_greenEns_eq` | `FixedInteraction.lean` |
  | B.3 | `hubH_green_not_injective` | `TwoModeFixedU.lean` |
  | C.1 gap theorem | `rdm1Ens_eq_of_gap`, `eq_of_greenEns_eq_of_gap` | `FixedInteraction.lean` |
  | R4 dimer | `greenMat_hubbardDimer`, `selfEnergy_hubbardDimer`, `isChemGap_hubbardDimer`, `hubbardDimer_green_determines_h` | `HubbardDimer.lean` |
  | U.1–U.3 | `eq_of_pole_separated`, `mem_candidates`, `eq_of_pole_separated_nested`, `eq_of_pole_separated_unique` | `Uniqueness.lean` |
  | U.5 | `eq_of_hk_green` | `Uniqueness.lean` |
  | U.6 | `hubbard_green_determines_h_all` | `TwoModeFixedU.lean` |
  | U.7 | `sigma2_onsite_diag`, `density_of_greenMat_eq_onsite` | `HubbardSigma2.lean` |
  | Thermal G is the G of the Gibbs state | `gibbs_eq_sum_gibbsWeight`, `greenState_gibbs` | `GibbsState.lean` |
  | B4.3, T → 0 limit of the thermal G | `tendsto_greenEns_gibbsWeight`, `tendsto_greenEns_canonWeight` | `GibbsState.lean` |
  | B4.9, B4.10, thermal V-rep set | `rdm1Ens_eq_of_gibbs`, `eq_of_greenEns_eq_of_gibbs`, `exists_isThermalVRepBy`, `IsThermalVRepBy.unique`, `selfEnergy_eq_of_isThermalVRepBy` | `Thermal.lean` |
  | L.1–L.3 | `rdm1Ens_diag_eq_of_gibbs`, `eq_of_greenEns_diag_eq_of_gibbs`, `diag_eq_of_greenEns_diag_eq_of_gap` | `LocalGreen.lean` |

  Check every name against the source before printing it. The blueprint labels are `thm:green-*` in
  `qm_green.tex`.
- **C. Numerical details.**
  - Sector exact diagonalization.
  - Matsubara solvers at fixed μ.
  - Definitions of the round-trip defect, d_rep and d_loc.
  - Fit bounds and parameters.

## Figures

1. **The nested sets.** A schematic of Herglotz ⊃ N-rep ⊃ V-rep, with markers for the physical G, a KFG-branch G, the
   R5.2 G and an approximate G.
2. **Hubbard atom.** The two Σ_c branches on the imaginary axis, with the closed form switching at η = U/2; inset: the
   G₀' of the spurious branch. Data: closed forms in proposal §5a; no script needed.
3. **Two modes.** The V-representable set at fixed U (|a − b| ≥ U for pure states, plus the degenerate family) inside
   the N-representable set, in pole/weight coordinates. Data: A.1 / A.3′ formulas.
4. **Ring at finite T.** Round-trip defect and d_rep against U for HF, 2B, GW and T-matrix (one-shot and
   self-consistent), at L = 4 and 6. Data: `numerics/green/green_ring_thermal.py`. The L = 6 d_rep fits are not run (hours);
   either run them or plot only the round trip at L = 6.
5. **Optional: the non-convex ring.** Interleaved particle and hole poles at T = 0, against thermal weights f(ω) at
   T > 0. Data: `numerics/green/green_uniqueness.py` and `green_fixed_w_gap.py`.

## Before and while writing (open items)

- **Self-approved statements.** §5g (B4.9, B4.10, the thermal V-representable set) and L.1–L.3 were approved by the
  agent under Miguel's 2026-11-29 instruction. Miguel must review them before submission.
- **L = 6 distance fits.** Run them, or report only the round trip at L = 6.
- **The T → 0 limit (B4.3).** Done: `tendsto_greenEns_gibbsWeight` (grand canonical; the limit ensemble is uniform on
  the minimizers of `E_k − μN_k`, i.e. the N-particle ground states when μ is in the gap) and
  `tendsto_greenEns_canonWeight` (canonical), in `QM/Green/GibbsState.lean`. Also there: the thermal G is the Green's
  function of the Gibbs density matrix (`greenState_gibbs`).
- **Numbers in §6.** Re-run `numerics/green/green_ring_thermal.py` for every number printed in the paper. The ranges above
  come from its docstring.
- **Citations.** Fetch each cited paper before citing it. Proposal §1 and §5h list them with the specific pages used
  (KFG p. 4).

## Style

- Follow the repository writing conventions (AGENTS.md).
- Theorems as numbered statements with physics hypotheses spelled out (fixed V, ensemble type, gap, temperature).
- No Lean syntax in the main text.
- Keep the narrative order: sets → uniqueness → branches → approximations. Every section should refer back to the
  thesis.
