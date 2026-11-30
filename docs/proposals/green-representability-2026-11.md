# Representability of the one-body Green's function (2026-11-29) — statements for approval

Roadmap items C2 (self-energy) and C7 (N-representability of G), extended to the small models of the
"one-point" literature. Per `AGENTS.md` §4, **every definition and statement below needs approval before it is proved.**
Nothing here is implemented or compiled. The Lean signatures are sketches and may change while they are written; any
change to a statement's meaning comes back for approval. Approve item by item (e.g. "O1–O3 yes, T4 change …").

## 1. Motivation and literature

A series of papers studies Hedin's equations, the Kadanoff–Baym equation and the self-consistent Dyson equation on
models so small that the functional equations become algebraic or ordinary differential equations:

- Lani, Romaniello, Reining, NJP **14**, 013056 (2012): "one-point model" (one point in space, spin and time).
- Berger, Romaniello, Tandetzky, Mendoza, Brouder, Reining, NJP **16**, 113025 (2014): the full equation in one point.
  Its general solution has a free constant `C(v, y₀)`. They pick the physical one by asking that `y → y₀` as `v → 0`
  *and* that `C` be Taylor-expandable in `v`, and they write that "it is a major challenge to find constraints that a
  physical solution should satisfy". In one point, GW is a quartic with four roots. The usual iteration stops converging
  and oscillates for `4λ y₀² v > 2`.
- Tandetzky, Dewhurst, Sharma, Gross, PRB **92**, 115125 (2015): GW-type equations have many solutions, and two
  theorems explain why the iterative methods in use find the one connected to `v = 0`.
- Tarantino, Romaniello, Berger, Reining, PRB **96**, 045124 (2017), on the Hubbard atom: the self-consistent Dyson
  equation (SCDE) has exactly one solution *if the self-energy functional's domain is restricted to the physical Green's
  functions*. They conclude that "the conditions to be imposed on the search of G in order to restrict it to the physical
  ones are not known in the general case."
- Kozik, Ferrero, Georges, PRL **114**, 156402 (2015); Rossi, Werner, J. Phys. A **48**, 485202 (2015) (zero
  dimensions); Van Houcke et al., SciPost Phys. **16**, 133 (2024); Eßl et al., PRL (2026): the functional Σ[G] has
  several branches, and the skeleton series can converge to the wrong one.
- Lin, Lindsey, PNAS **115**, 2282 (2018) and ARMA (2021): a rigorous Luttinger–Ward theory for *bosonic* Gibbs
  measures, whose domain is exactly the set of representable G. There is no fermionic analogue.

**Thesis.** The missing constraints are representability conditions: G must be the Green's function of an actual
quantum state. There are two levels:

- **(N)** N-representability: G comes from an N-particle state of *some* number-conserving Hamiltonian.
- **(V)** Interacting v-representability: G comes from the ground state(s) of `h + W` for a *fixed* interaction `W`. This
  is the Hohenberg–Kohn level, where lattice HK and generic HK in this repository connect.

What representability decides in the smallest models:

- **One mode (one spin-orbital).** `n² = n`, so every number-conserving Hamiltonian is `εn + const` and there is no
  interaction. Every representable G equals `G₀ = (z − ε)⁻¹`, at level (N) as well as (V). This explains Berger et al.'s
  λ = 1 result (y = y₀) by the Pauli principle. It also shows that their λ = ½ model, whose solution depends on `v`, and
  every GW root at `v > 0` lie outside the representable set.
- **Two modes, pure N = 1 states.** G has at most two poles with complementary rank-one weights. For `W = U n₁n₂` the
  self-energy is static and equals the Hartree–Fock self-energy exactly.
- **Two modes, ensembles (Hubbard atom).** The first dynamical self-energy appears: `Σ(z) = Σ_HF + U² γᵀ(1 − γᵀ)
  (z − ε − Uγᵀ)⁻¹`. Its dynamical part vanishes exactly when the state is pure.

## 2. Conventions (existing code)

- `Fock M`, `FockOp M`, `cre`, `ann`, `numTot`, `oneBody h = Σ h_ij c_i† c_j`, `twoBody V`, `ham h V`
  (`QM/ManyBody/{Fock,Number,OneBody,HartreeFock}`).
- `rdm1 Ψ` with `γ_ij = ⟨c_i† c_j⟩`. In the Lehmann representation the hole weights add up to `γᵀ`
  (`(γᵀ)_ij = ⟨c_j† c_i⟩`). Below, `n := γᵀ`.
- `greenMat H Ψ z` is the matrix `G_ij(z)`, `Im z > 0`; `imPart A = (A − Aᴴ)/2i` (`QM/Green/{Lehmann,Spectral}`).
- `IsNState N Ψ` and `IsNEnsemble N w Ψ` (`QM/ManyBody/RDM`).
- Retarded functions only. The time-ordered function (C1 remainder) is not needed for the items below.

## 3. Proposed definitions

**D1 (free Green's function).** `greenFree h z := (z • 1 − h)⁻¹`.

**D2 (number conservation).** `IsNumConserving (H : FockOp M) : Prop := Commute H numTot`.

**D3 (ensemble Green's function).** `greenEns H w Ψ z := Σ k, (w k : ℂ) • greenMat H (Ψ k) z`.

**D4 (self-energy).** `selfEnergy h G z := (z • 1 − h) − (G z)⁻¹`, i.e. `Σ = G₀⁻¹ − G⁻¹`. This is the approved
`def:self-energy`; the free part `h` is an explicit argument.

**D5 (N-representable).** `IsNRepGreen N G` means: there are a Hermitian, number-conserving `H` and an ensemble
`(w, Ψ)` of eigenvectors of `H` with `IsNEnsemble N w Ψ` such that `G z = greenEns H w Ψ z` for all `Im z > 0`.
`IsNRepGreenPure N G` is the same with a single state.

**D6 (V-representable for fixed `V`).** `IsVRepGreen V N G` means: there are a Hermitian `h` and an ensemble of
N-particle *ground states* of `ham h V` (minimal energy among N-particle states) such that `G = greenEns (ham h V) w Ψ`
on `Im z > 0`.

*Decision needed (D6):* which ensembles are allowed when the ground state is degenerate? The choices are (a) any
ensemble of ground states, (b) the equal-weight ensemble, which is the T → 0 limit of the Gibbs state, or (c) both, as
two definitions. Kozik et al. and Tarantino et al. work with Gibbs states (needs B4). My recommendation is (c): (a) is
the natural convex object, and (b) makes the map from `G₀` to `G` single-valued.

## 4. Proposed statements

### O. Free Green's functions and one mode

**O1 (one-body Hamiltonians).** For `h` Hermitian and *any* normalized `Ψ` (not necessarily an eigenstate),
`greenMat (oneBody h) Ψ z = greenFree h z` for `Im z > 0`.
*Proof idea:* `[c_i, oneBody h] = Σ_l h_il c_l`, so `c(t) = e^{−iht} c` and `{c_i(t), c_j†} = (e^{−iht})_ij`, which
is a multiple of the identity.

**O2 (one mode has no interaction).** For `M = 1`: `twoBody V = 0` for every `V`, and every Hermitian number-conserving
`H` equals `oneBody (ε) + c • 1` with `ε, c ∈ ℝ`.

**O3 (one mode: representable means free).** For `M = 1`, every N-representable G (pure or ensemble, `N ∈ {0, 1}`) is
of the form `greenFree ε` for some `ε ∈ ℝ`. In particular every V-representable G equals the free G of the same `ε`.

### C2. Self-energy (approved informally as `thm:herglotz` on 2026-11-26; Lean form to confirm)

**S1 (invertibility).** For `H` Hermitian, `Ψ` a normalized eigenvector and `Im z > 0`, `greenMat H Ψ z` is invertible.
The same holds for ensembles.

**S2 (Herglotz bound).** Under the same hypotheses, `imPart (G z)⁻¹ − (Im z) • 1` is positive semidefinite. As a
consequence `−imPart (selfEnergy h G z)` is positive semidefinite for every Hermitian `h`.
*Proof idea:* `G = Σ_k W_k/(z − ω_k)` with `W_k ⪰ 0` and `Σ W_k = 1`. Kadison–Schwarz for the unital positive map
`f ↦ Σ_k f(k) W_k` gives `G G† ⪯ Σ_k W_k/|z − ω_k|²`. Hence `−Im G ⪰ Im z · G G†`, and
`Im G⁻¹ = G⁻¹(−Im G)G⁻† ⪰ Im z`.

**S3 (first moment and Hartree–Fock limit).** For `H = ham h V` Hermitian and number-conserving, and `Ψ` an N-particle
eigenstate: `Σ_k ω_k W_k = h + Σ_HF[γ]`, where `Σ_HF` is the Hartree–Fock self-energy of `V`, written with the
existing `pairForm`. Consequently `selfEnergy h G z → Σ_HF[γ]` as `|z| → ∞` along `z = iη`. This is the second half of
`thm:herglotz`.

### N. Necessary conditions for N-representability (general `M`)

**N1 (hole and particle parts).** For a normalized `Ψ`, the hole weights add up to `γᵀ` and the particle weights to
`1 − γᵀ`. The same holds for ensembles. With `rdm1` (B2/B3) this gives `0 ⪯ γ ⪯ 1` and `tr γ = N`.

**N2 (pole counting).** If `H` is number-conserving and `Ψ` is an N-particle eigenstate, every hole weight comes from an
(N−1)-particle eigenvector and every particle weight from an (N+1)-particle eigenvector. So G has at most
`choose M (N−1)` hole poles and `choose M (N+1)` particle poles, each carrying a rank-one weight.

(Deliberately *not* proposed: removal poles below addition poles. That is convexity of `E(N)`, which fails in general,
ROADMAP §6.5.)

### T. Two modes, N = 1 (`M = 2`, `W = U n₁ n₂`, i.e. the Hubbard atom when the two modes are ↑ and ↓)

**T1 (pure N-representable G, classification).** For `M = 2`, `IsNRepGreenPure 1 G` holds iff there are a rank-one
orthogonal projector `P` and `a, b ∈ ℝ` with `G z = P/(z − a) + (1 − P)/(z − b)` for `Im z > 0`. Then `P = γᵀ`,
`a = E_Ψ − E_vac` and `b = E₂ − E_Ψ`.

**T2 (fixed U, non-degenerate ground state).** Let `h` be Hermitian with eigenvalues `e₁ < e₂` and eigenprojectors
`P₁, P₂`, and let `Ψ` be the N = 1 ground state of `ham h V_U`, where `V_U` encodes `U n₁n₂`. Then
- (a) `G z = P₁/(z − e₁) + P₂/(z − e₂ − U)`;
- (b) `selfEnergy h G z = U • P₂ = Σ_HF[γ]` for all `z`: the self-energy is static and Hartree–Fock is exact;
- (c) **HK for G:** `h ↦ G` is injective on `{h | e₁ < e₂}`, for every fixed `U`;
- (d) the image is `{P/(z − a) + (1 − P)/(z − b) | P rank-one projector, b − U > a}`. This is the V-representable set,
  a proper subset of the T1 family.

**T3 (Hubbard atom, ensembles).** Let `h = ε • 1` (degenerate N = 1 ground state) and take any ensemble of the two
N = 1 ground states, with `n = γᵀ` (`0 ⪯ n ⪯ 1`, `tr n = 1`). Then
- (a) `G z = n/(z − ε) + (1 − n)/(z − ε − U)`;
- (b) `selfEnergy (ε • 1) G z = U(1 − n) + U² n(1 − n) (z − ε − U n)⁻¹`, whose first term is `Σ_HF[γ]`;
- (c) the dynamical part vanishes identically iff the ensemble is pure, i.e. iff `n` is a projector.

At half filling (`n = ½`) this is the textbook `Σ = U/2 + (U/2)²/(z − ε − U/2)`.

**T4 (uniqueness of the SCDE on the representable set).** Fix `U` and the ensemble convention (b) of D6. Then:
- every V-representable G determines its `h`, which gives a well-defined map `L : G ↦ greenFree h`;
- with `S[G] := L[G]⁻¹ − G⁻¹`, the equation `G = G₀ + G₀ S[G] G`, solved for `G` in the V-representable set, has
  exactly one solution for every `h`, namely the physical one.

This is Tarantino et al.'s statement, made precise, for two modes.

## 5. Research questions after T1–T4 (no statements yet)

- **R1 (spurious branches).** At half filling the pointwise inversion gives
  `Σ_c[G] = (−1 ± √(1 + U²G²))/(2G)`, the two Kozik–Ferrero–Georges branches. Show that the SCDE built on the "wrong"
  branch, or on the skeleton series continued beyond its radius, has solutions, and that every one of them violates
  S2, N1 or T3. To be explored numerically with a sympy script first.
- **R2 (approximations).** Are self-consistent GW, second Born and T-matrix solutions for the Hubbard atom
  N-representable? Which of their roots satisfy S2 and N1? Can imposing representability during self-consistency
  repair an approximation, as N-representability conditions do in RDMFT?
- **R3 (one-point models).** Make precise that the λ = ½ one-point model of Berger et al. has no representable
  realization, and find the smallest representable model that shows their phenomena (multiple GW roots, oscillating
  iterations).
- **R4 (Hubbard dimer).** Four modes with N = 2: the smallest pure-state model with a dynamical self-energy. It connects
  to the lattice-HK machinery in `DFT/Lattice`.
- **R5 (sufficiency).** For two modes, are S2 + N1 + N2 sufficient for N-representability? That would be a first
  complete answer to C7.
- **R6 (zero-dimensional integrals).** In the integral (Euclidean) formulation, the many solutions correspond to
  integration contours (Garcia, Guralnik, Guralnik, hep-th/9612079), and representability means a positive measure
  (Hankel positivity). Bosonic first; fermions need a Berezin integral, which Mathlib lacks.

## 5a. R1 made concrete: the two branches of `Σ[G]` for the Hubbard atom (statements pending approval)

Setting: the Hubbard atom with a degenerate level, `h = ε`, `U ≠ 0`, and the equal-weight ground-state ensemble
(`n = ½`, the `T → 0` limit of the Gibbs state, i.e. the Kozik–Ferrero–Georges setting at `T = 0`). Write
`w = z - ε - U/2` and `a = U/2`. By T3, `G(z) = w / (w² - a²) · 1` and `Σ(z) = (U/2 + a²/w) · 1`.
Checked numerically (`/tmp/.../scratchpad/r1.py`, not in the repository).

- **R1.1 (the closed-form skeleton relation).** The exact correlation self-energy `Σ_c = Σ - U/2` satisfies
  `Σ_c² + Σ_c G⁻¹ = a² · 1` for every `Im z > 0`. This quadratic relation is what the skeleton series resums.
- **R1.2 (two branches).** The relation has exactly two solutions among scalar matrices `s · 1`: the physical
  `Σ_c = a²/w` and the spurious `Σ_c' = -w`. They differ for every `z` in the upper half plane (`w² ≠ a²` there).
- **R1.3 (the Herglotz property does not exclude the spurious branch).** `Σ' = U/2 - w` satisfies
  `-Im Σ'(z) = Im z > 0`, i.e. S2.
- **R1.4 (representability does).** (a) `Σ'(iη)` has no limit as `η → ∞`, so it violates S3 (`Σ → Σ_HF` finite).
  (b) The corresponding "non-interacting" Green's function `G₀' = (G⁻¹ + Σ')⁻¹ = (1/a + 1/(z - ε - U)) · 1` is not
  the free Green's function `(z - h')⁻¹` of any Hermitian `h'` (indeed `z G₀'(z)` is unbounded, so `G₀'` is not of
  Lehmann form with weights adding up to `1`).
- **R1.5 (Kozik–Ferrero–Georges at `T = 0`).** At half filling (`ε = -U/2`, so `w = z`) and on the imaginary axis
  `z = iη`, the principal-branch closed form `Σ_c^+[G] = (-1 + √(1 + U² G²)) / (2G)` equals the physical `a²/(iη)`
  for `η ≥ U/2` and the spurious `-iη` for `0 < η < U/2`. The branches cross at `η = U/2`, where
  `1 + U² G² = 0`.

Reading: the pointwise self-energy functional is two-valued (KFG); the Herglotz property is not enough to select
the branch, but the high-frequency limit S3 and the representability of `G₀` are. This is the "domain" restriction
of Tarantino et al. made explicit.

Lean: `QM/Green/Branches.lean`, on top of T3 (`selfEnergy_hubH_eps`) and S3.

## 5b. R5 made concrete: the complete N-representable set of two modes (statements pending approval)

Setting: two modes, one particle, ensembles of eigenstates of one Hermitian number-conserving `H` (`IsNRepGreen 1`).
Checked numerically on random `H` and ensembles (`/tmp/.../scratchpad/r5.py`, not in the repository).

- **R5.1 (characterization).** `IsNRepGreen 1 G` iff there are an orthonormal basis `u₁, u₂` of `ℂ²`
  (`P₁ = u₁u₁†`, `P₂ = u₂u₂† = 1 - P₁`), a weight `p ∈ [0, 1]` and real `a₁, a₂, b₁, b₂` with
  **`a₁ + b₁ = a₂ + b₂`** such that, for `Im z > 0`,
  `G(z) = p P₁/(z - a₁) + (1-p) P₂/(z - a₂) + p P₂/(z - b₁) + (1-p) P₁/(z - b₂)`.
  Here `a_k = λ_k - E_∅`, `b_k = E₁₂ - λ_k` (`λ_k` the one-particle levels) and the constraint is
  `a_k + b_k = E₁₂ - E_∅`. The degenerate level and the pure states (T1, `p ∈ {0, 1}`) are special cases.
- **R5.2 (the generic necessary conditions are not sufficient).**
  `G(z) = ¼ Σ_{x ∈ {0, 1, 2, 10}} (z - x)⁻¹ · 1` is Herglotz, has four simple poles with positive semidefinite
  weights adding up to `1` (it satisfies S1, S2, N1 and the bound of R3.2), but is not N-representable: each residue
  `¼ · 1` has rank 2, while the weights of R5.1 have rank at most 1 and there are only four of them.

Reading: on top of the Herglotz/sum-rule conditions, representability imposes (i) a pairing of the poles by a
common sum `E₁₂ - E_∅` and (ii) weights that are rank-one projectors of one orthonormal basis, shared across the
pairs with complementary weights. This answers C7 completely for two modes and one particle.

Lean: `QM/Green/TwoModeEnsemble.lean`.

## 5c. Fixed interaction `W` (statements approved 2026-11-29)

The V-representability question: `V` (the interaction `W`) is fixed and only the Hermitian `h` varies. Two
observations frame it.
- On two modes every two-body `V` acts as `U n₀ n₁`, because `c_i† c_j† c_l c_k` vanishes unless `i ≠ j` and
  `k ≠ l`. So "fixed `W`" there means "fixed `U`" (the Hubbard atom), and T2/T4 already cover parts of it.
- S3 gives `M₁ = h + Σ_HF^V[γ]` for **every** eigenstate. So the first moment of `G` determines `h` once `γ` is
  known, and the question becomes whether `G` determines `γ`.

Numerical checks are in `/tmp/.../scratchpad/fixedW.py` and `b3.py` (not in the repository):
- random `h` and random Hermitian `V`, with `M = 3, 4` modes and all `N`, 200 samples;
- the two-mode counterexample B.3.

Notation: `M₁[G] := lim_{η→∞} iη (iη G(iη) - 1)` (the first moment, extracted from `G` alone). `E_N^0` is the
lowest `N`-particle energy of `ham h V`.

### A. Two modes, fixed `U`: the complete V-representable sets (cheap; assembles T2, T4, R5)

- **A.1 (`N = 1`, any ground-state ensemble; any real `U`).** `IsVRepGreen (hubbardV U) 1 G` iff either
  - (P) `G(z) = P/(z - a) + (1 - P)/(z - b)` with `P = uu†` a rank-one projector and `b - U > a`, or
  - (D) `G(z) = ρ/(z - e) + (1 - ρ)/(z - e - U)` with `ρ` any density matrix (Hermitian, `ρ ⪰ 0`, `tr ρ = 1`).

  (P) is the non-degenerate case (`a = e₁`, `b = e₂ + U`). (D) is the degenerate level `h = e·1`, where the
  ground space is the whole one-particle space; the pure states with `b - U = a` lie in (D).
- **A.2 (equal-weight ensemble).** `IsVRepGreenEq (hubbardV U) 1 G` iff (P), or (D) with `ρ = ½`.
- **A.3 (V-representable is strictly smaller than N-representable).** In the R5.1 family:
  - A pure two-pole `G` with `b - U < a` is N-representable but not V-representable at this `U`. It is the
    Green's function of the **excited** one-particle state.
  - A mixture `0 < p < 1` with `a₁ ≠ a₂` is N-representable, but V-representable for **no** `U`. Mixtures of
    non-degenerate levels are not ground-state ensembles.
  - Conversely, a pure two-pole `G` with `b > a` is V-representable for every `U < b - a`. So for pure states `G`
    does not determine `U`, while (D) with `ρ` not a projector does (`U = b - a`).
- **A.3′ (correction of A.3, approved 2026-11-29).** A.3 as drafted is false:
  - B.3 is a counterexample to its first bullet: relabelling the poles turns an excited-state `G` into a ground-state `G`.
  - Coinciding poles break its second bullet.
  - In its third bullet only `|U|` is determined.

  Corrected, all at `N = 1` and as consequences of A.1 and the uniqueness of residues:
  - (a) A pure two-pole `G = P/(z - a) + (1 - P)/(z - b)` (`P` rank one, any real `a, b`) is V-representable at `U`
    iff `|a - b| ≥ U`. For `U ≤ 0` every such `G` is. For `U > 0` the ones with `|a - b| < U`, among them the free
    `(z - a)⁻¹` (`a = b`), are N- but not V-representable.
  - (b) A `G` with more than two distinct poles is V-representable for no `U`. In particular the R5.1 mixtures with
    `0 < p < 1` and three or four distinct poles are N- but not V-representable.
  - (c) If `U ≠ 0` and `G` is of form (D) with `ρ` not a projector (both eigenvalues in `(0, 1)`), then `G` is
    V-representable at `U'` iff `U' = ±U` (`e' = e + U`, `ρ' = 1 - ρ` for `-U`). So `G` determines `|U|`, not `U`.
    A pure `G` determines no `U`: by (a) it is representable for every `U ≤ |a - b|`.
- **A.4 (`N = 0`, general `M`, any `V`).** `IsNRepGreen 0 G ↔ IsVRepGreen V 0 G ↔ ∃ h'` Hermitian with
  `G = (z - h')⁻¹`.

  The vacuum is the only 0-particle state, and `V` vanishes on one-particle states. This generalizes R5's `N = 0`
  from `M = 2` to any `M`.
- **A.5 (`N = 2` on two modes, any `U`).** V-representable = N-representable = the free set: `G = (z - h')⁻¹` with
  `h' = (tr h + U)·1 - h`, and every Hermitian `h'` is reached. (`N = M` for general `M` is the particle–hole mirror
  of A.4, but `V` acts on the `(M−1)`-particle sector. It is optional and not cheap.)

### B. Fixed-`W` Hohenberg–Kohn theorem for `(G, γ)` (cheap; any `M`, any `V`, any eigenstate)

- **B.0 (definition: the lesser Green's function).** `G^<_ij(t) = i ⟨Ψ, c_j† c_i(t) Ψ⟩`, the hole half of the
  anticommutator in `greenRet`, so that `G^<_ij(0) = i γ_ji`. It is introduced so that the occupations have a
  Green's-function name; the theorems below use only `G^<(0)`, i.e. `γ`.
- **B.1 (inversion formula).** If `Ψ` is a normalized eigenstate (not necessarily a ground state, any `N`) of
  `ham h V`, then `M₁[G] = h + Σ_HF^V[γ]`, so `h = M₁[G] - Σ_HF^V[γ]`. The same holds for any ensemble of
  eigenstates of one `ham h V`, with `γ` the ensemble `γ`. (S3 rearranged, plus the moment as a limit.)
- **B.2 (HK for the pair).** Fix `V`. If eigenstate ensembles of `ham h V` and `ham h' V` have the same retarded `G`
  on the upper half plane and the same `γ` (equivalently the same `G^<(0)`), then `h = h'`.

  No ground-state, genericity or `v`-representability assumption is needed, unlike density HK on a lattice, which
  fails. The inversion is explicit and single-valued, in contrast to the two-valued `Σ[G]` route (R1).
- **B.3 (`γ` is needed for eigenstates).** Two modes, `U ≠ 0`, any `A`:
  - `h = diag(0, A)` with mode 1 occupied, and
  - `h' = diag(U, A - U)` with mode 0 occupied

  have the same `G = P₀/(z - U) + P₁/(z - A)`, but `h ≠ h'` and `γ ≠ γ'`. Both states are eigenstates; for
  `A > 2U > 0` the second is the ground state of `h'` and the first an excited state of `h`. So the retarded `G`
  alone does not determine `h` once excited states are allowed.

### C. The retarded `G` alone, for ground states (general theorem plus an open part)

- **C.1 (HK for `G^R` at a gapped particle number; any `M`, any `V`).** Fix `V` and `N`. Let `h, h'` be Hermitian,
  each with a ground-state ensemble in the `N`-particle sector (`IsVRepGreen`, any weights) and each with a strict
  chemical-potential gap `E_{N+1}^0 + E_{N-1}^0 > 2 E_N^0` (vacuous for `N = 0, M`). If the two retarded Green's
  functions agree on the upper half plane, then `γ = γ'` and `h = h'`.

  Proof:
  - In a ground state with a gap, every hole pole `E_N^0 - E_{N-1,m}` is `≤ E_N^0 - E_{N-1}^0`, which is strictly
    below every particle pole `E_{N+1,n} - E_N^0 ≥ E_{N+1}^0 - E_N^0`.
  - So for `μ` in the gap, `γᵀ` is the sum of the residues of `G` below `μ` (N1).
  - For the two Hamiltonians, with gaps around `μ ≤ μ'`, the difference `γ'ᵀ - γᵀ` is the sum of the residues of
    the common `G` in `[μ, μ')`. That sum is positive semidefinite with trace `N - N = 0`, hence zero.
  - Then B.1 gives `h = h'`.

  T2(c) is the special case `M = 2`, `N = 1`, pure, `U ≥ 0`. The gap there is `e₂ - e₁ + U > 0`, and the T2
  counterexample (`U < 0`, `e₂ + U = e₁`) is exactly a zero gap. Checked numerically: the residues below `μ` add up
  to `γᵀ` in all gapped samples and fail in the non-convex ones. The residue machinery is `residue_eq_of_lehmann`
  (R5).
- **C.2 (open, numerics first; pairs with R4).** Without a gap (`E_{N+1}^0 + E_{N-1}^0 = 2 E_N^0`, a pole shared
  by particle and hole weight), does `G^R` still determine `h` for ground states and repulsive `V`, on 3–4 modes
  (the Hubbard dimer)? Search numerically for `h ≠ h'` with the same ground-state `G`. Statements only after that.

  Results (2026-11-29, `scripts/green_fixed_w_gap.py`):
  - **Repulsion does not imply a gap.** For generic repulsive `V` the minimum over `h` of `E_{N+1}^0 + E_{N-1}^0 - 2E_N^0`
    stayed above `λ₂ = min spec(V on two particles)` (`M = 3–6`; immediate for `N = 1`). But the 4-site Hubbard ring at
    `N = 3`, `0 < U ≲ 4.6`, has a negative gap (pair binding, White et al. 1992). A uniform `ε Σ n_i n_j` shifts the gap by
    exactly `ε`, so a strictly repulsive `V` can be non-convex. The gap hypothesis of C.1 is genuinely needed.
  - **No counterexample to uniqueness.**
    - In the non-convex ring the poles interleave, so the C.1 cut fails. But no cut carries weight exactly `N`, so no
      gapped `h'` matches.
    - Near it, `h ↦ G` has full-rank Jacobian (64/64).
    - A global least-squares search found no `h' ≠ h`. This is weak evidence: the landscape is rugged.
  - **Open:** prove local or global uniqueness for non-convex ground states. Exactly gapless degenerate points make `G`
    discontinuous in `h`.

### D. The second moment for general `V` (medium; the interaction-dependent necessary conditions)

- **D.1 (structure of `Σ₂`).** For a normalized eigenstate (or eigenstate ensemble) of `ham h V`, write
  `R_i = [c_i, V] - Σ_k Σ_HF^V[γ]_ik c_k`. Then
  `Σ₂ = M₂ - M₁² = (⟨{R_i, R_j†}⟩)_ij ⪰ 0`.
  - `R` does not involve `h`.
  - `{R_i, R_j†}` is at most quartic, so `Σ₂` is a function of `(V, γ, Γ)` alone, with `Γ = rdm2`.
  - Proof: `⟨{[A, H], B}⟩ = -⟨{A, [B, H]}⟩` in an eigenstate, and `⟨{R_i, c_j†}⟩ = 0` by the definition of `M₁`.

  Checked numerically, including the `h`-independence of `R`.
- **D.2 (explicit form).** `Σ₂ = K_V[γ, Γ] - Σ_HF^V[γ]²`, with `K_V` written out in terms of the `V` entries. For
  the Hubbard atom with `N = 1` (`Γ = 0`) this gives back `U² n(1 - n)` (S4).
- **D.3 (necessary condition for fixed `V`).** If `G` is V-representable (or comes from any eigenstate ensemble of
  some `ham h V`), then:
  - its `Σ₂` (from S4) equals `K_V[γ, Γ] - Σ_HF^V[γ]²` for some N-representable pair `(γ, Γ)` with the `γ` of `G`;
  - in particular `Σ₂ ⪰ 0`.

  This is the condition that separated GW/2B from the T-matrix numerically (R2), and it links `G`-representability
  to RDMFT through `Γ`.

Lean: A in `QM/Green/TwoModeComplete.lean` (A.4 in `Representability.lean`); B and C.1 in a new
`QM/Green/FixedInteraction.lean` (imports HighFrequency, TwoModeComplete); D in `QM/Green/HighFrequency.lean` or a
new `QM/Green/SecondMoment.lean`.

## 5d. R4 made concrete: the Hubbard dimer (statements approved 2026-11-29)

Setting: four modes `(1↑, 1↓, 2↑, 2↓)`. Here `h = -t (c†_{1σ} c_{2σ} + h.c.)` (symmetric dimer, real `t ≠ 0`), and
`V = U (n_{1↑} n_{1↓} + n_{2↑} n_{2↓})` (any real `U`). Throughout, `N = 2` (half filling) and `c = √(U² + 16t²)`.
Bonding and antibonding orbitals are `b_σ = (c_{1σ} + c_{2σ})/√2` and `a_σ = (c_{1σ} - c_{2σ})/√2`. Checked
symbolically (sympy, scratch script `r4sym.py`, not in the repository).

- **R4.1 (spectrum and ground state).** The sector spectra are:
  - `N = 1`: `±t`, each twice.
  - `N = 2`: `(U - c)/2`, `0` (three times, the triplet), `U`, `(U + c)/2`.
  - `N = 3`: `U ± t`, each twice.

  The two-particle ground state is unique, `E₀ = (U - c)/2`, with an explicit singlet `Ψ₀`.
- **R4.2 (Green's function).** In the bonding/antibonding basis `G` is diagonal, the same for both spins:
  - `G_b(z) = (½ + 2t/c)/(z - (U/2 + t - c/2)) + (½ - 2t/c)/(z - (U/2 + t + c/2))`,
  - `G_a(z) = (½ - 2t/c)/(z - (U/2 - t - c/2)) + (½ + 2t/c)/(z - (U/2 - t + c/2))`.

  These are four distinct poles per spin with weights in `(0, 1)`, for a pure state.
- **R4.3 (dynamical self-energy).** `Σ_b(z) = U/2 + (U²/4)/(z - (U/2 + 3t))` and
  `Σ_a(z) = U/2 + (U²/4)/(z - (U/2 - 3t))`.
  - For `U ≠ 0`, `Σ` is not static: the dimer is the smallest pure-state model with a dynamical self-energy (contrast
    R3.1: on two modes a pure state has a static `Σ`).
  - The poles of `Σ` (`U/2 ± 3t`) are not excitation energies of `H`.
- **R4.4 (moments).** `Σ_HF = U/2` and `Σ₂ = U²/4 = U² n(1 - n)` with `n = ½`, an instance of S3 and D.2.
- **R4.5 (gap, and C.1 applies).** `E₃⁰ + E₁⁰ - 2E₂⁰ = c - 2|t| ≥ 2|t| > 0` for every `U`. So by C.1, among all
  Hermitian `h'` (4×4) whose `N = 2` ground levels have a gap, the dimer's `G` determines `h'` (it is `h`).
- **R4.6 (numerics, optional, `scripts/`).** The asymmetric dimer (`ε₁ ≠ ε₂`), with GW, second Born and T-matrix
  compared with the exact `G` (Romaniello, Guyot, Reining, J. Chem. Phys. **131**, 154111 (2009); Carrascal et al.,
  J. Phys.: Condens. Matter **27**, 393001 (2015)). Measures:
  - violations of the necessary conditions (S2, N1, S4/D.2 with `Σ₂`);
  - whether the C.1 cut gives `tr γ = 2`;
  - whether the effective `h` recovered by B.1 (`h = M₁ - Σ_HF[γ]`) matches.

Lean plan:
- **Generalization (cheap).** A general lemma computing `greenMat` from explicit eigen-decompositions: if
  `c_j†Ψ = Σ_k α_{jk} φ_k` and `c_iΨ = Σ_l β_{il} χ_l`, with orthonormal eigenvectors `φ_k` (energies `E_k`) and `χ_l`
  (energies `F_l`), then `G_ij(z) = Σ_k conj(α_{ik}) α_{jk}/(z - (E_k - E)) + Σ_l β_{il} conj(β_{jl})/(z - (E - F_l))`.
  It avoids the abstract sector eigenbases and is reusable for any explicit model.
- **Dimer.** Explicit vectors in `Fock 4` (16 entries); algebra with `c² = U² + 16t²`.
- **Minimality and gap.** Lower bounds on the `N = 1`, `N = 3` sectors through the one-particle spectrum `±t` and
  particle–hole. On `N = 2`, a sum-of-squares or explicit eigenbasis on the 6-dim sector.
- **File.** `QM/Green/HubbardDimer.lean`.

## 5e. Uniqueness beyond the gap (statements approved 2026-11-29)

C.1 recovers `γ` from `G` by cutting the poles at a chemical-potential gap. Without a gap (non-convex `E(N)`,
e.g. the 4-site Hubbard ring at `N = 3`), particle and hole poles interleave and there is no cut. What survives
is the residue bookkeeping. Write `P(G)` for the poles of `G` and `R_x` for the residue at `x`; both are
determined by `G` (`residue_eq_of_lehmann`).

Fix `V` and `N`. For an ensemble of `N`-particle eigenstates of `h + V` (any energies), call `x` a **hole point**
or a **particle point** if the hole or the particle weight at `x` is nonzero. Call the ensemble
**pole-separated** if no point is both.

- **U.1 (the hole set determines `γ` and `h`).** If the ensemble is pole-separated with hole points `S`, then
  `γᵀ = Σ_{x∈S} R_x`, `tr Σ_{x∈S} R_x = N`, and `h = M₁[G] - Σ_HF^V[(Σ_{x∈S} R_x)ᵀ]` (B.1).
- **U.2 (finite ambiguity).** With `V` and `G` fixed, any `h` for which some pole-separated `N`-particle eigenstate
  ensemble of `h + V` has Green's function `G` is one of the matrices
  `M₁[G] - Σ_HF^V[(Σ_{x∈S} R_x)ᵀ]`, `S ⊆ P(G)`, `tr Σ_S R_x = N`. So there are at most `2^{|P(G)|}` of them.
- **U.3 (uniqueness criterion; generalizes C.1).** Two pole-separated `N`-particle eigenstate ensembles (of `h + V`
  and `h' + V`) with the same `G` have `γ = γ'` and `h = h'` if either:
  - (a) their hole sets are nested (`S ⊆ S'` or `S' ⊆ S`). Then `Σ_{S'∖S} R_x` is positive semidefinite with trace
    `0`, and every pole carries a nonzero residue. C.1 is the case where `S`, `S'` are initial segments.
  - (b) `S` is the only subset of `P(G)` with residue trace `N`. This is a condition on `G` alone.
- **U.4 (numerics, `scripts/`).** For the non-convex 4-site Hubbard ring (`U = 2`, `N = 3`, small perturbations that
  lift the degeneracy and keep the gap negative):
  - check pole separation; it holds, with the closest particle and hole poles `0.02` apart;
  - check that the true hole set is the only trace-`N` subset among those differing from it inside the overlap
    window, and by up to `k` swaps outside it (meet-in-the-middle). Exhaustive search over all `2^98` subsets is
    out of reach.
- **Open (not proposed).** Competitors with a mixed point, where a pole carries both kinds of weight. Then
  `γ'ᵀ = Σ_{S'} R_x + θ` with `0 ⪯ θ ⪯ R_y`, and the trace condition no longer singles out `S`. The gapless case of
  C.2 is exactly a mixed point at `μ`. Excluding mixed competitors needs more than `G`'s residues, for example the
  ground-state property itself, or the second moment `Σ₂ = K_V[γ, Γ] - Σ_HF Σ_HF†` of D, which involves `Γ`.

Lean: `QM/Green/Uniqueness.lean`, on top of `FixedInteraction` (C.1: `greenEns_eq_ensSector`, `sum_smul_eq_of_lehmann`,
`eq_of_sum_lt_of_trace`). U.3(a) needs the "every Lehmann pole of an ensemble has nonzero residue" fact, which
holds for the merged pole set of `G`.

## 5f. Mixed-pole competitors and a sharper test (statements approved 2026-11-29)

U.3 excludes only pole-separated competitors. Two further tools need no separation.

**Thread 1: the Hohenberg–Kohn inequality for `G`.** If `G` is the same, so is `M₁`. By B.1 this gives
`h - h' = Σ_HF[γ' - γ]`. Adding the variational inequalities of the two ground states gives
`0 ≤ ⟪h - h', γ' - γ⟫ = 2 Re pairForm(V, η, η)` with `η = γ' - γ` (`energy_eq_rdm`, `linear_eq_fockMat`).

- **U.5 (HK inequality; no separation needed).** Fix `V` and `N`. Let `Ψ` be ensembles of `N`-particle ground states
  of `h + V` (energy `E`) and `Ψ'` of `h' + V` (energy `E'`), with the same Green's function. Then
  `0 ≤ Re pairForm(V, η, η)`, `η = γ' - γ`. If moreover `Re pairForm(V, η, η) ≤ 0`, every state of `Ψ'` with positive
  weight has energy `E` under `h + V`. So if the ground state of `h + V` is strictly unique (every `N`-state with
  energy `≤ E` is a phase multiple of `Ψ₀`), then `γ' = γ` and `h' = h`.
- **U.6 (two modes, `U ≥ 0`, any `N`).** On two modes `pairForm(V, η, η) = U det η`, and `det η ≤ 0` for traceless `η`.
  So for `U ≥ 0` the Green's function of a strictly unique ground state determines `h` against **every** ground-state
  competitor, mixed poles included. This extends T2(c) to all `N` and all competitors. The `U < 0` counterexample
  of T2 is exactly where `U det η > 0`.
- **Limitation.** For the Hubbard dimer and ring, charge-transfer `η` makes `pairForm` positive, so U.5 alone does not
  decide uniqueness there.

**Thread 2: a sharper test than traces.** For on-site Hubbard interactions (modes `(site, spin)`) and a
spin-diagonal `γ`, the rest operator of D is `R_{iσ} = U c_{iσ}(n̂_{iσ̄} - n_{iσ̄})`. Hence
`(Σ₂)_{iσ,iσ} = U² ⟨(n̂_{iσ̄} - n_{iσ̄})²⟩ = U² n_{iσ̄}(1 - n_{iσ̄})`, which involves `γ` only. Since `Σ₂` is fixed by `G`,
every competitor's diagonal densities satisfy `n'(1 - n') = n(1 - n)` orbital by orbital.

- **U.7 (Lean).** The identity `diag Σ₂ = U² n_{σ̄}(1 - n_{σ̄})`, for on-site Hubbard interactions on any number of sites
  and eigenstate ensembles with spin-diagonal `γ`. Corollary: two such ensembles with the same `G` have, orbital by
  orbital, `n' = n` or `n' = 1 - n`.
- **U.8 (numerics).** Non-convex ring with spin-symmetric perturbations (`N = 3`, gap `-0.014`). All 16 alternative hole
  sets within `1e-6` of trace `N` pass the matrix bounds `0 ⪯ γ' ⪯ 1`. None passes the `Σ₂` condition: the true set
  satisfies it to `3e-15`. Run more samples and record them in `scripts/green_uniqueness.py`.

Lean: U.5, U.6 in `QM/Green/Uniqueness.lean` (needs `energy_eq_rdm`, `linear_eq_fockMat`); U.7 in
`QM/Green/SecondMoment.lean` or a new `QM/Green/HubbardSigma2.lean`.

## 5g. Finite temperature: the thermal `G` determines `h` without a gap (self-approved 2026-11-29)

Miguel's instruction (2026-11-29): "Do not ask for approval, just follow the plan you gave me." The statements below
are logged as self-approved under that instruction and are open to revision.

The gap in C.1 is needed only because the retarded `G` does not say which poles are hole poles. In a grand-canonical
Gibbs state, detailed balance says it: a pole at `ω` carries the hole fraction `f(ω) = 1/(e^{β(ω-μ)} + 1)`.

- **B4.8(b), ensemble form (Lean).** For any weights `w_k` on an orthonormal eigenbasis `φ_k` of `H`, with
  `X_kl(i) = ⟨φ_k|c_i|φ_l⟩`: `G(z) = Σ_{k,l} (w_k + w_l) X_kl X_kl† / (z - (E_l - E_k))` and
  `γᵀ = Σ_{k,l} w_l X_kl X_kl†`.
- **B4.2, existence part (Lean).** A number-conserving Hermitian `H` has an orthonormal eigenbasis of states with
  definite particle numbers (`numBasis`, indexed by configurations).
- **Detailed balance and fluctuation–dissipation (Lean).** For `w_k = e^{-β(E_k - μN_k)}/Z`: if `N_l = N_k + 1` then
  `w_l = f(E_l - E_k)(w_k + w_l)`; and `X_kl = 0` otherwise. Hence `γᵀ = Σ_ω f(ω) Res_ω G`.
- **B4.9 (Lean).** For fixed `β, μ` (any real values), two Gibbs ensembles of any two Hermitian Hamiltonians with the
  same `G` have the same `γ`.
- **B4.10 (Lean; Mermin-type HK theorem for `G`).** For fixed `V, β, μ`, the thermal `G` of `h + V` determines `h`.
  No gap and no uniqueness of the ground state are needed.

**Consequences.**

1. At `T > 0` the map `h ↦ G` (fixed `V`) is injective on the whole parameter space. The `U < 0` non-injectivity of B.3
   and T2 is a zero-temperature effect: there, the two Hamiltonians have different thermal Green's functions.
2. The V-representable thermal Green's functions are in bijection with `h`. So `Σ[G] := G₀[h(G)]⁻¹ - G⁻¹` is
   **single-valued on the V-representable set**. This is the rigorous finite-dimensional form of the invertibility that
   Kozik, Ferrero and Georges (PRL 114, 156402 (2015), p. 4) attribute to Potthoff (EPJB 32, 429 (2003)) for
   `G₀⁻¹ = iω_n + μ - t`. Their second (unphysical) `G₀` carries a frequency-dependent hybridization `Δ(iω_n)`, so it is
   not `(iω_n + μ - h)⁻¹` for any Hermitian `h`. Hence the KFG branch lies outside the V-representable domain of `Σ[G]`,
   which is the multi-valuedness that representability removes.
3. `β` and `μ` are **not** determined by `G` in general: for `V = 0` the thermal `G` is `(z - h)⁻¹` at every `β, μ`.
   Open: a quantitative (stability) version, since residues of small weight make the inversion ill-conditioned (U.4).
4. **Representability test at `T > 0` (round trip).** By B.1 and B4.10, `G` is V-representable at `(V, β, μ)` iff
   `G = G_th[h_rec]` with `h_rec = M₁[G] - Σ_HF[γ[G]]`, where `γ[G] = Σ_ω f(ω) Res_ω G`. For a self-consistent
   Φ-derivable approximation `h_rec = h` exactly, so its `G` is V-representable **only if it is exact**.
5. **Numerics** (`scripts/green_ring_thermal.py`, Hubbard ring L = 4 at `β = 5, 10`, with and without on-site
   disorder). All approximations (HF, 2B, GW, T-matrix; one-shot and self-consistent) are Herglotz; the
   self-consistent ones satisfy B.1 exactly, but none is V-representable. The round-trip defect equals the error
   (0.15–0.94), and even the distance to the whole V-representable set (local fit over all `h'`) is 0.015–0.55,
   with the nearest representable `G` belonging to an `h'` far from `h`. The local test (fixed hopping, on-site
   potentials only) gives the same picture. One-shot 2B is closest to both the exact `G` and the representable set;
   self-consistency moves every scheme away from both. L = 6 (round trip only): same ordering, errors 5–10× smaller
   (0.007–0.21); the 4-site ring is special (degenerate HF levels at the Fermi level).
6. Lean, set form: `IsThermalVRepBy V β μ h G`; `exists_isThermalVRepBy` (every `h` has one),
   `IsThermalVRepBy.unique`, `selfEnergy_eq_of_isThermalVRepBy` (`Σ[G]` single-valued on the set).

### Local Green's function with fixed hopping (L.1–L.3; self-approved 2026-11-29, done)

The lattice (DMFT, spectral-density-functional) question: hopping and interaction fixed, does the **local**
`G_aa(z)` determine the on-site potentials? Yes, for every density–density interaction
`W = ½ Σ U_ab c_a† c_b† c_b c_a` (on-site and extended Hubbard, lattice Coulomb with spin-orbital modes), because the
diagonal of `Σ_HF[γ]` is `½ Σ_b (U_ab + U_ba) n_b - U_aa n_a`, a function of the occupations only.

- **L.1 (Lean).** At fixed `β, μ` the diagonal of the thermal `G` determines all `n_a = γ_aa`, for any two Hamiltonians.
- **L.2 (Lean).** Fixed density–density `W`, `β`, `μ`: equal local `G` give `h_aa = h'_aa`; with fixed hopping `h = h'`.
- **L.3 (Lean).** The same at `T = 0` for `N`-particle eigenstate ensembles with a chemical-potential gap: the diagonal
  parts of the Lehmann weights are positive semidefinite with trace `N`, so C.1's trace argument works on the diagonal.
- **Not covered.** Interactions with exchange-type or pair-hopping terms, where `Σ_HF[γ]_aa` involves off-diagonal `γ`;
  and the converse (characterizing which local `G` arise), which is the DMFT representability question proper.

## 5h. Literature check (2026-11-29)

- **Lin, Lindsey**, PNAS 115, 2282 (2018) (arXiv 1711.07191) and ARMA (2021) (Part II, arXiv 1809.02901). The
  Luttinger–Ward functional is constructed rigorously for **Gibbs measures** (Euclidean lattice field theory; real
  symmetric matrices; bosonic), as a concave dual in the spirit of Levy–Lieb and Mermin, with a one-to-one map between
  non-interacting and interacting Green's functions. They state that its existence for fermions is under debate. Our
  B4.10 is the fermionic, finite-Fock-space analogue of the injectivity part, for one-body `h` (no hybridization), at
  fixed `V, β, μ`. It is weaker than Lin–Lindsey's in that it gives no characterization of the image and no
  variational principle.
- **Kozik, Ferrero, Georges**, PRL 114, 156402 (2015). Two branches of `Σ[G]` for the Hubbard atom
  (`G = [1/(z+U/2) + 1/(z-U/2)]/2`, `T = 0.5`), for the Anderson impurity and the 2D Hubbard model; the skeleton series
  converges to the unphysical branch at strong coupling. Page 4: the map is invertible when `G₀` has the lattice form
  without hybridization (their ref. 17, Potthoff 2003); the unphysical `G₀` has a dynamical hybridization.
- **Potthoff**, Condens. Matter Phys. 9, 557 (2006) (cond-mat/0406671): non-perturbative (functional-integral)
  construction of the Luttinger–Ward functional; universality.
- **Vučičević et al.**, PRB 97, 125141 (2018): an extra unphysical stationary point in cluster DMFT (nested cluster
  scheme), attractive from the first vertex divergence on. **Van Houcke et al.**, SciPost Phys. 16, 133 (2024):
  self-consistent skeleton series of order `N → ∞` converges to `G_∞ ≠ G_exact` at strong coupling (Hubbard atom).
  **Thunström et al.**, PRB 98, 235107 (2018): analytic irreducible-vertex divergences of the Hubbard atom.
  **Farid**, arXiv 2108.10903: disputes the KFG conclusion for uniform states.
- **For our story:** the literature frames multi-valuedness as a property of `Σ[G]` on all `G`. Our results restrict the
  domain to the V-representable set (fixed `V`), where `Σ[G]` is single-valued at every `T > 0` (B4.10) and, at
  `T = 0`, in a gap (C.1), for pole-separated competitors (U.3), or for `U ≥ 0` on two modes (U.6). The open question
  is the characterization of the V-representable set, i.e. which conditions an iterative scheme must enforce.

## 6. Files and order of work

| Order | Items | File | Depends on |
|---|---|---|---|
| 1 | D1, O1 | `QM/Green/Free.lean` | Lehmann |
| 2 | D3, D4, S1, S2 | `QM/Green/SelfEnergy.lean` | 1 |
| 3 | D2, D5, D6, N1, N2 | `QM/Green/Representability.lean` | 2, RDM, Number |
| 4 | O2, O3 | `QM/Green/OneMode.lean` | 3 |
| 5 | T1–T3 | `QM/Green/TwoMode.lean` | 3 |
| 6 | T4 | `QM/Green/TwoMode.lean` | 5 |
| 7 | S3 | `QM/Green/SelfEnergy.lean` | HartreeFock |

All of this is in `QM` (generic many-body theory); nothing is DFT-specific. The blueprint gets a section
"Representability of the Green's function" in `qm_green.tex` once statements are approved. Each order step is one
commit.

## Approval log

| Date | Item | Decision (Miguel) |
|---|---|---|
| 2026-11-29 | D1–D6, O1–O3, S1–S3, N1–N2, T1–T4 | approved |
| 2026-11-29 | D6 ensemble convention | both: (a) any ensemble of ground states and (b) the equal-weight ensemble, as two definitions |
| 2026-11-29 | T3/T4 temperature | zero temperature first |
| 2026-11-29 | Order of work | B4 (Gibbs states, `docs/proposals/b4-gibbs-2026-11.md`) before this proposal |
| 2026-11-29 | D6(b) fix: `IsVRepGreenEq` requires `0 < n` (otherwise `G = 0` is representable vacuously) | approved |
| 2026-11-29 | Helpers: sector eigenbases, `IsNGround`, `greenMat_add_const`, `oneBody` commutators | approved |
| 2026-11-29 | D1–D6, O1–O3, S1–S2, N1–N2 | done (1ba2b31..bbb8998) |
| 2026-11-29 | T1–T4 | done (`QM/Green/TwoMode.lean`) |
| 2026-11-29 | **Correction**: T2(c) and T4 need `U ≥ 0`. For `U < 0` and `e₂ + U = e₁` the two poles merge, `G = (z - e₁)⁻¹` for every eigenvector `u`, and `h ↦ G` is not injective | approved |
| 2026-11-29 | S3 | done (`QM/Green/HighFrequency.lean`: `sum_lehmannPole_smul_weight`, `tendsto_selfEnergy`) |
| 2026-11-29 | R1.1–R1.5 (§5a), scalar self-energies in R1.2; generalize where cheap (any ensemble with `n = ½`, any `ε`, `U ≠ 0`) | approved |
| 2026-11-29 | **Correction**: R1.2 — the two roots coincide at `w² = -a²` (`z = ε + U/2 + i|U|/2`, the crossing point of R1.5); stated as "exactly two roots, equal iff `w² = -a²`" | approved |
| 2026-11-29 | R1.1–R1.5 | done (`QM/Green/Branches.lean`) |
| 2026-11-29 | R3 → numerical GW exploration (option (a)); R3.1 (pure two-mode `G` ⇒ static `Σ`), R3.2 (two-mode ensembles have ≤ 4 poles); GW script into `scripts/` | approved |
| 2026-11-29 | R3.1, R3.2 | done (`QM/Green/TwoModeEnsemble.lean`); GW exploration in `scripts/gw_hubbard_atom.py` |
| 2026-11-29 | R2 → numerics (GW, second Born, T-matrix, projected iterations); S4 (second moment `Σ_k ω_k² W_k = ⟨{[[c_i,H],H],c_j†}⟩`, `Σ(z) = Σ_HF + Σ₂/z + o(1/z)` with `Σ₂ = M₂ - M₁²`, Hubbard atom `Σ₂ = U² n(1-n)`); script and SURPRISES update | approved |
| 2026-11-29 | S4 | done (`QM/Green/HighFrequency.lean`, `QM/Green/TwoModeEnsemble.lean`); R2 numerics in `scripts/gw_hubbard_atom.py` |
| 2026-11-29 | R5.1, R5.2 (§5b); also N = 0 and N = 2 on two modes (expected: exactly the free `(z - h')⁻¹`, Hermitian `h'`) | approved |
| 2026-11-29 | R5.1, R5.2, N = 0, 2 | done (`QM/Green/TwoModeComplete.lean`) |
| 2026-11-29 | **Refinement**: `IsVRepGreenEq V N G := ∃ h, IsVRepGreenEqBy V N h G` (same meaning; names the representing `h`) | approved |
| 2026-11-29 | §5c fixed `W`: A.1–A.5, B.0–B.3, C.1, D.1–D.3 approved; C.2 numerics only. Order: B.0–B.2 → C.1 → A → D → C.2 with R4 | approved |
| 2026-11-29 | B.0–B.3 | done (`QM/Green/FixedInteraction.lean`) |
| 2026-11-29 | C.1 | done (`QM/Green/FixedInteraction.lean`: `eq_of_greenEns_eq_of_gap`); generalized from ground-state ensembles to any eigenstate ensembles whose levels share a gap `μ` (`IsChemGap`; `isChemGap_of_convex` gives the convexity form) |
| 2026-11-29 | A.1, A.2, A.4, A.5 | done (`QM/Green/TwoModeFixedU.lean`: `isVRepGreen_hubbard_iff`, `isVRepGreenEq_hubbard_iff`, `isVRepGreen_hubbard_two_iff`; `QM/Green/FixedInteraction.lean`: `isNRepGreen_zero_iff`, `isVRepGreen_zero_iff` for any `M`; A.5 gives `G = (z - h - U)⁻¹`) |
| 2026-11-29 | **Correction**: A.3 as drafted is false in all three bullets; corrected statements A.3′ in §5c | approved |
| 2026-11-29 | A.3′(a)–(c) | done (`QM/Green/TwoModeFixedU.lean`: `isVRepGreen_pure_iff`, `not_isVRepGreen_of_three_poles`, `isVRepGreen_deg_iff`) |
| 2026-11-29 | D.1–D.3 | done (`QM/Green/SecondMoment.lean`: `moment2_sub_sq`, `restOp_ham`, `posSemidef_sigma2`, `sigma2_eq_kV`, `tendsto_selfEnergy_second_kV`, `sigma2_eq_of_rdm`, `tendsto_selfEnergy_second_kV_ens`); D.1 holds for any Hermitian `H`; `Σ₂ = K_V[γ, Γ] - Σ_HF Σ_HF†` checked numerically for `M = 2–4` |
| 2026-11-29 | C.2 | numerics done (`scripts/green_fixed_w_gap.py`): no counterexample to uniqueness; repulsion does not imply a gap (4-site Hubbard ring, pair binding, also with a strictly repulsive uniform term); non-convex points locally injective; see §5c C.2 |
| 2026-11-29 | R4.1–R4.6 (§5d) and the general decomposition lemma | approved; Lean for the symmetric dimer, the asymmetric dimer numerically (R4.6) |
| 2026-11-29 | R4.1–R4.5 and the decomposition lemma | done (`QM/Green/Explicit.lean`, `QM/Green/HubbardDimer.lean`); R4.1 as `IsNGround` (uniqueness of the ground state not formalized), R4.5 as `IsChemGap` with `μ = U - \|t\| - E₀` plus the C.1 corollary; R4.6 numerics pending |
| 2026-11-29 | R4.6 | numerics done (`scripts/green_hubbard_dimer.py`): exact `G`/`Σ` match the Lean forms; one-shot HF, 2B, GW, T-matrix tested by S2, the C.1 cut (`tr = N`), B.1 inversion and D (`diag Σ₂ = U² n(1-n)`); all keep the C.1 particle-number cut; B.1 fails for all three when asymmetric, D fails for GW and T-matrix even when symmetric; 2B passes everything only in the symmetric case. **Correction**: a first version reported a T-matrix failure of the C.1 cut, due to a sign error in the pole form of the pp propagator, found by comparing with the Matsubara implementation |
| 2026-11-29 | R4.6 follow-up: self-consistency | numerics (`scripts/green_dimer_selfconsistent.py`): self-consistent 2B, GW, T-matrix restore B.1 exactly (one-shot ones violate it when asymmetric), but move `G` away from the exact one (one-shot 2B is exact for the symmetric dimer) and over-polarize the density; all Herglotz and gapped; `D` for self-consistent GW/T-matrix not measured (truncation-limited) |
| 2026-11-29 | U.1–U.4 (§5e) | approved |
| 2026-11-29 | U.1–U.3 | done (`QM/Green/Uniqueness.lean`: `rdm1Ens_eq_sum_res`, `eq_of_pole_separated`, `mem_candidates`, `eq_of_pole_separated_nested`, `eq_of_pole_separated_unique`) |
| 2026-11-29 | U.4 | numerics done (`scripts/green_uniqueness.py`): the non-convex ring is pole-separated and satisfies U.3(b) in the explored neighbourhood, but the margin is tiny (many residues of trace 1e-8–1e-3): generic but ill-conditioned |
| 2026-11-29 | U.5–U.8 (§5f) | approved |
| 2026-11-29 | §5g B4.9, B4.10 (thermal uniqueness), B4.2 existence, B4.8(b) ensemble form | self-approved under Miguel's instruction "Do not ask for approval, just follow the plan you gave me"; done (`QM/Green/Thermal.lean`) |
| 2026-11-29 | L.1–L.3 (local `G`, density–density `W`, fixed hopping) | self-approved under the same instruction; done (`QM/Green/LocalGreen.lean`) |
| 2026-11-29 | U.5–U.8 | done: U.5 `hk_green`, `eq_of_hk_green`; U.6 `hubbard_green_determines_h_all` (`QM/Green/Uniqueness.lean`); U.7 `sigma2_onsite_diag`, `sigma2_eq_of_greenMat_eq`, `density_of_greenMat_eq_onsite` for a general on-site interaction (partner involution) and single eigenstates (`QM/Green/HubbardSigma2.lean`); U.8 numerics in `scripts/green_uniqueness.py` (the `Σ₂` condition removes all near-`N` alternatives) |

## Decisions needed from Miguel

1. Approve, change or reject D1–D6, O1–O3, S1–S3, N1–N2 and T1–T4.
2. D6: which ensemble convention for degenerate ground states, (a), (b) or both?
3. T3/T4 at T > 0: wait for B4 (Gibbs states) or do the T = 0 ensembles first? (Recommendation: T = 0 first.)
4. §5c (fixed `W`): approve, change or reject A.1–A.5, B.0–B.3, C.1, D.1–D.3; C.2 is numerics only. Order of work.
5. §5d (R4, Hubbard dimer): approve, change or reject R4.1–R4.6, and the general decomposition lemma.
6. §5e (uniqueness beyond the gap): approve, change or reject U.1–U.4.
7. §5f (mixed-pole competitors, sharper test): approve, change or reject U.5–U.8.
