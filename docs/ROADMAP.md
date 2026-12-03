# Roadmap: quantum mechanics → many-body theory → Green's functions → DFT

Living document: update the status table, the track entries and the log as things land. Finished work is documented in the
blueprint and [`MODULES.md`](MODULES.md); this file keeps only status, pointers and the plans for open items.
Structure and rules: [`ARCHITECTURE.md`](ARCHITECTURE.md), [`AGENTS.md`](AGENTS.md). Main results: [`MAIN_RESULTS.md`](MAIN_RESULTS.md).

## 0. Strategy

Two lanes run in parallel.

- **Fast lane: everything exact in finite dimensions** (finite Hilbert spaces, lattices, finitely many modes): the postulates of
  QM, angular momentum, Fock space and Wick's theorem, Green's functions and linear response, Hartree–Fock, RDMFT, lattice DFT
  and TDDFT. Provable today with Mathlib; this is where lean_dft gets its speed.
- **Slow lane: continuum operator theory** (unbounded spectral theorem, Stone, Kato–Rellich, Hardy, Coulomb self-adjointness,
  then Lieb–Thirring, Lieb–Oxford, Thomas–Fermi). Genuine analysis, reviewed upstream at human speed. **Physlib is building
  this lane**; we contribute there instead of duplicating it.

The lanes meet through **limit theorems** (lattice → continuum, finite volume → thermodynamic limit), each research-grade.

## 1. Where things live

| Material | Library / source |
|---|---|
| Pure mathematics Mathlib lacks | `ForMathlib` → Mathlib PRs |
| Basic QM (expectation values, uncertainty, unbounded operators, bounded Stone) | **Physlib**, re-exported by `QM/Basic.lean` |
| Density matrices, partial trace, entropy, channels | **Physlib's `QuantumInfo`** |
| Fermionic Wick algebra (QFT form) | **Physlib** `QFT/PerturbationTheory/WickAlgebra` (cannot express state expectations) |
| Finite-dimensional QM, many-body theory, Green's functions, response | `QM` → PhyslibAlpha → Physlib |
| Density-functional theory | `DFT` |

Not in Mathlib v4.36.0 (checked 2026-11-25): unbounded spectral theorem, unbounded Stone, Kato–Rellich, Hardy. The
unbounded spectral theorem and Stone's theorem are proved in **PhyslibAlpha** (unreviewed, not importable; checked
2026-11-30, see E1–E2); Kato–Rellich and Hardy are in neither; explicit (θ, φ) coordinates on spheres (only `Measure.toSphere`); Fock space and CAR/CCR as Hilbert
space objects (now ours, B1).

## 2. Status at a glance (2026-11-30)

Status: ✅ done · 🟡 partly done · ⬜ not started.

| Track | Done | Open |
|---|---|---|
| A. Finite-dimensional QM | A1–A6, A4+, A4++ stages A–D, A7 Tiers 1–2 | A7 Tier 3 (optional) |
| B. Many-body, finitely many modes | B1–B4, B3+ | B5 Borland–Dennis and pinning (proposal) |
| C. Green's functions | C1–C3, exchange/GW derivatives (C5), C7 for small models and fixed interaction | C4, rest of C5, C6, C7 in general |
| D. DFT | D0, D4, D5, D6, D7 | D1–D3 |
| E. Continuum operator theory | E1, E2 upstream (PhyslibAlpha), E3 | E4–E6 (with Physlib) |
| F. Research frontier | F1 numerics/paper side | F1 in Lean, F2, F3 |

## 3. Tracks

### A. Foundations of QM, finite-dimensional (`QM/Finite`, `QM/Spin`, `QM/AngularMomentum`, `QM/ManyBody`)
- A1 ✅ States, observables, Born rule, uncertainty (Physlib; bridge `QM/Finite/States`, sanity theorem `QM/Finite/Qubit`).
- A2 ✅ Time evolution, Ehrenfest, propagator, adiabatic theorem (`QM/Finite/{Evolution,Propagator,Adiabatic,Riesz}`).
- A3 ✅ Schmidt decomposition, natural orbitals.
- A4 ✅ N spins ½, su(2) ladder theorem. A4+ ✅ angular momentum: spin-j, coupling, Clebsch–Gordan, Racah, 3j/6j/9j,
  Biedenharn–Elliott, orbital `L` on harmonic polynomials, bridge to Physlib's `𝐋` (`QM/AngularMomentum`).
- A4++ ✅ Spherical harmonics. Stages A–D give restriction to the sphere, orthogonality, explicit normalized
  harmonics and their completeness in L²(S²) (`QM/AngularMomentum/SphericalHarmonics`, §6.1).
- A5 ✅ Ground states, configurations, Slater determinants, (anti)symmetrizers.
- A6 ✅ Kato cusp conditions (plan in §6.2; blueprint `qm_cusp.tex`). Tier 1 radial cusp `u'(0) = μ q u(0)`
  (`ForMathlib/Analysis/ODE/RadialCusp`); Tier 2 spherical averages, `(Δψ)‾ = ψ̄'' + (d-1)/r ψ̄'`, the 3D cusp at a
  Coulomb centre and hydrogen (`ForMathlib/Analysis/{SphericalAverage,SphericalLaplacian,RadialLaplacian}`,
  `QM/Schrodinger/Cusp`); Tier 3 Jastrow factor, `½ΔF = V`, the gauge `ψ = e^F φ` and Kato's nuclear and
  electron–electron cusps from the factorisation (`QM/Schrodinger/KatoCusp`). **Kato's theorem** for every `H²`
  eigenfunction (2026-12-01): `ψ = e^F φ'` with `φ' ∈ C¹` and Kato's cusp conditions at every two-particle coalescence
  (`QM/Schrodinger/{JastrowCut,CoulombNull,KatoRegularity,KatoGauge,KatoTheorem}`), via the cut-off gauge, the Bessel
  kernel and an L^p bootstrap (no Calderón–Zygmund; proposal `kato-regularity-2026-11.md`, K1–K5). **Steiner's density
  cusp** (K6, 2026-12-01): `ρ̄'(0⁺) = -2Z_k ρ(R_k)` for every eigenfunction, no decay hypothesis, and `ρ` is the
  marginal of `|ψ|²` (`QM/Schrodinger/{KatoLocal,DensityCusp,DensityMarginal,SteinerCusp}`).
- A7 ✅ Sturm oscillation theorem (statements in `blueprint/src/chapters/sturm.tex`, **approved 2026-11-29**; plan in §6.3).
  Tier 1 ✅ Jacobi matrices (`ForMathlib/LinearAlgebra/Matrix/Jacobi`) and the open chain (`DFT/Lattice/Basic/Chain`).
  Tier 2 ✅ Sturm–Liouville on `[0, 1]` via the Prüfer angle (`ForMathlib/Analysis/SturmLiouville/{Prufer,Oscillation}`).
  Tier 3 (Courant's nodal theorem) optional, not started.

### B. Many-body theory with finitely many modes (`QM/ManyBody`, `QM/Finite/{Gibbs,KMS,GibbsVariational}`)
- B1 ✅ Fock space with Jordan–Wigner signs, CAR, number operator, particle–hole, bridges to the lattice and spin code.
- B2 ✅ One-body operators, 1-RDM conditions, density N-representability, 2-RDM (P, Q, G), mode rotations, Coleman.
- B3 ✅ Slater states and Wick's theorem (`QuasiFree`), mixed quasi-free states (`QuasiFreeMixed`), Hartree–Fock and Lieb's
  variational principle (`HartreeFock`). Conventions: `γ_ij = ⟨c_i† c_j⟩`, `D_ij,kl = ⟨c_i† c_j† c_l c_k⟩`.
- B3+ ✅ No unfilled shells in Hartree–Fock (Bach–Lieb–Loss–Solovej), HF equations (`HartreeFockAufbau`).
- B4 ✅ Gibbs states (statements approved 2026-11-29; proposal deleted when done,
  `git show d152c4d:docs/proposals/b4-gibbs-2026-11.md`). For any Hermitian matrix `K` (Physlib candidates):
  `QM/Finite/Gibbs` (Gibbs state, `Z > 0`, positivity, Physlib `MState`, the ensemble form in every eigenbasis, the
  T → 0 limit `Q / Tr Q`); `QM/Finite/KMS` (complex-time Heisenberg picture, KMS identity, analyticity, KMS characterizes
  the Gibbs state); `QM/Finite/GibbsVariational` (Gibbs variational principle with its equality case, the identity
  `Tr(ρK) − S/β − F = D(ρ‖ρ_β)/β` with Physlib's entropies, Peierls–Bogoliubov). The uniqueness uses Peierls–Jensen with
  its equality case instead of the strict Klein inequality, which Physlib lacks (the strict Klein inequality for Gibbs
  states follows). Fock space (`QM/Green/GibbsState`): the Gibbs state of `H − μN` is the `gibbsWeight` ensemble of
  `QM/Green/Thermal`; the canonical state `gibbsN`; B4.9–B4.10 (thermal uniqueness) in `QM/Green/Thermal`.
  Not done: `Commute` and `MState` for the canonical `gibbsN` (cheap if needed).
- B5 ⬜ Borland–Dennis constraints for `∧³ℂ⁶`, then Schilling's pinning (proposal, high risk; plan in §6.4).

### C. Green's functions, exact in finite dimensions (`QM/Green`, `QM/Response`)
Statements for C1–C3 are in the blueprint (Part III), approved 2026-11-26.
- C1 ✅ Retarded Green's function, Lehmann representation, spectral function for an eigenstate; ensembles, and the thermal
  (Gibbs-weight) Lehmann form (`QM/Green/Thermal`); the Green's function `greenState` of a density matrix, equal to the
  ensemble `G` for Gibbs states, and its T → 0 limit (`QM/Green/GibbsState`); sanity theorems: the Hubbard atom (`QM/Green/TwoMode`) and the
  Hubbard dimer at half filling (`QM/Green/HubbardDimer`); greater, lesser, advanced and time-ordered functions of any
  density matrix, their relations, `G^A = (G^R)†` for stationary states, and their Lehmann forms (`QM/Green/RealTime`).
- C2 ✅ Self-energy via Dyson's equation; Herglotz property (`QM/Green/SelfEnergy`); HF self-energy of the exact γ as
  the large-|z| limit and the second moment `Σ = Σ_HF + Σ₂/z + o(1/z)` (`QM/Green/HighFrequency`), with
  `Σ₂ = K_V[γ, Γ] − Σ_HF²` positive semidefinite (`QM/Green/SecondMoment`).
- C3 ✅ Galitskii–Migdal energy formula in a chemical-potential gap (`QM/Green/GalitskiiMigdal`).
  Koopmans’ frozen-orbital addition and removal energies (`QM/ManyBody/Koopmans`). Exact poles from nonzero
  adjacent-sector transition weights, and the quasiparticle equation at a finite self-energy limit
  (`QM/Green/Quasiparticle`).
- C4 ⬜ Matsubara formalism (KMS ⇒ (anti)periodicity, Matsubara sums as residues). Specified 2026-12-03 in
  `SPEC.md` (lean_dft#1): imaginary-time Green's function of any Hermitian `K`, (anti)periodicity and the jump at
  `τ = 0`, the Lehmann form at Matsubara frequencies, the high-frequency tail, fermionic Matsubara sums, and
  `G^M(iω_n) = G^R(μ + iω_n)` for `ω_n > 0` (`QM/Finite/Matsubara`, `QM/Green/Matsubara`; acceptance tests in
  `tests/acceptance/Matsubara*.lean`).
- C5 🟡 Finite-grid variational derivatives (approved 2026-12-03): exchange Φ[G] generates the Fock exchange
  self-energy; GW Ψ[G,W] generates the GW self-energy and bubble polarization (`QM/Green/Variational`).
  Open: the convergent small-coupling expansion and first- and second-order Feynman rules.
  Later: Luttinger–Ward / Baym–Kadanoff theory and stationarity of the two-variable grand potential at self-consistency.
- C6 ⬜ Two-particle Green's functions, Kubo formula, f-sum rule, fluctuation–dissipation.
- C7 🟡 Representability of the one-body Green's function (the proposal, all
  sections done, merged 2026-11-30 and then deleted: `git show d152c4d:docs/proposals/green-representability-2026-11.md`). Done:
  - N-representability: general necessary conditions; one mode (every representable `G` is free); two modes (Hubbard atom,
    uniqueness of the self-consistent Dyson equation, the complete N-representable set, where the generic conditions are
    not sufficient) (`QM/Green/{Representability,OneMode,TwoMode,TwoModeEnsemble,TwoModeComplete,Vacuum}`).
  - Spurious branches of `Σ[G]` for the Hubbard atom (Kozik–Ferrero–Georges): the wrong branch is Herglotz but not
    representable (`QM/Green/Branches`).
  - Fixed interaction (Hohenberg–Kohn theorems for `G`): `(G, γ)` determines `h`; the retarded `G` determines `h` in a
    charge gap, for pole-separated competitors, and for `U ≥ 0` on two modes; the V-representable sets of two modes; the
    Hubbard dimer; the on-site `Σ₂` test (`QM/Green/{FixedInteraction,TwoModeFixedU,Uniqueness,HubbardDimer,HubbardSigma2}`).
  - At fixed interaction and particle number, the trial energy reconstructed from each gapped pure ground-state
    Green's function bounds the target energy from above. A gapped target attains the minimum (`QM/Green/TrialEnergy`).
  - Finite temperature: the thermal `G` determines `h` without a gap, so `Σ[G]` is single-valued on the thermal
    V-representable set (`QM/Green/Thermal`); the local `G` determines on-site potentials (`QM/Green/LocalGreen`).
  - Numerics (GW, second Born, T-matrix against the representability tests; Hubbard atom, dimer, rings): `numerics/green/green_*.py`,
    `numerics/green/gw_hubbard_atom.py`.

  Open: uniqueness without a gap at T = 0 (C.2: numerics find no counterexample, no proof); sufficient conditions beyond
  two modes; a quantitative (stability) version of the thermal theorem; R6 (zero-dimensional
  integrals). Paper: `docs/proposals/green-paper-plan-2026-11.md`.

### D. DFT (`DFT`)
- D0 ✅ Lattice DFT (HK, generic HK, Kohn–Sham, TDDFT, RDMFT); continuum on a line (H¹₀, unique continuation, HK, Neumann
  walls, measure potentials).
- D1 ⬜ Adiabatic connection and coupling-constant integration of E_xc (lattice); exact conditions (concavity, piecewise
  linearity in N for ensembles).
- D2 ⬜ Sham–Schlüter equation (lattice); Kohn–Sham versus interacting response (Dyson-like equation with f_xc).
- D3 ⬜ RDMFT ↔ quasi-free states (B3).
- D4 ✅ Unified framework for finite-dimensional functional theories (Wang, Liebert, Penz, Schilling, arXiv:2606.06676;
  statements approved 2026-11-26; blueprint chapter `unified`; code in `DFT/Scope`).
  Stage 1 ✅ ranges, functionals, Lieb duality, Hohenberg–Kohn, critical states, ensemble v-representability, abelian ranges;
  instances: lattice DFT (`latticeScope`; the lattice Kohn–Sham existence proofs now go through it), RDMFT (Coleman), spin
  chains. Stage 2 ✅ eigenstate v-representability (no non-redundancy needed), continuity of `F_e`.
  Stage 3 ✅ reduction of scope, purification (`F_p` of the purified scope is `F_e`), Bloch sphere and ball, double qubit
  (exact `F_p`, `F_e < F_p` at an interior point). Not covered: w-ensemble purification (§VII.C), Lie-algebra scopes and
  moment maps (§VIII), generalized Pauli constraints.
- D5 ✅ Exact Kohn–Sham with Neumann walls and `H⁻¹` potentials (Corso's Theorems 2.12, 2.15, Lemma 6.2;
  `Line/GroundState/Neumann` and `Line/GroundState/KohnSham/Neumann`).
- D6 ✅ TDDFT on the torus `[0, 1]^D`, `D ≤ 3`: the Sobolev inverse problem (Lauritsen–Lewin–Oldenburg, arXiv:2611.22942,
  Theorem 2.6 and Lemmas 3.2–3.13): local existence and uniqueness of the mean-zero potential for admissible density
  trajectories (`DFT.Continuum.Torus.TimeDependent.Density.inverse_problem_position_weak_spectral`; blueprint chapter `tddft_sobolev`).
  Contributed by Stefano Pittalis, who maintains D6 and D7.
- D7 ✅ Current representability on an interacting quantum ring: a prescribed physical current is produced by a unique
  temporal vector potential on a short time interval (`DFT.Continuum.Torus.TimeDependent.Current.Ring.prescribedCurrent`,
  `Torus/TimeDependent/Current/Ring/Representability.lean`; operators and gauge transformations in `QM/ManyBody/Torus`). Contributed by
  Stefano Pittalis.

### E. Continuum operator theory (contributions to Physlib / Mathlib)
- E1 ✅ upstream: spectral theorem for unbounded self-adjoint operators and functional calculus, proved in PhyslibAlpha
  (`PhyslibAlpha/ProbabilisticTheory/HilbertSpace/Unbounded`, Tom Ole Diem; checked 2026-11-30 at Physlib `7d98388`,
  standard axioms only): `unboundedSpectralTheorem` (Cayley transform; domain = finite second moment),
  `unboundedSpectralTheorem_of_essentiallySelfAdjoint`, `continuousCalculus`, `measurableSpectralIntegral_isSelfAdjoint`.
  Nothing to do here; we use it once it reaches reviewed Physlib.
- E2 ✅ upstream: Stone's theorem in the same folder: `expUnitaryGroup` and its generator (`Flow/StoneAPI`), the converse
  `stoneCandidateGenerator_isEssentiallySelfAdjoint`, `stoneCandidateGenerator_reconstruction`; also Nelson's
  analytic-vector theorem and Weyl's criterion.
- E3 ✅ Hardy inequality; Kato–Rellich; **self-adjointness of atomic and molecular Hamiltonians** (flagship, Kato's
  theorem). Statements approved 2026-11-30: `blueprint/src/chapters/qm_continuum.tex`; plan in §6.7.
  Done: stage 1, Hardy's inequality for `d ≥ 3` (`ForMathlib/Analysis/Hardy`); stage 2, Physlib's kinetic operator is
  essentially self-adjoint on Schwartz functions, with closure `𝓕⁻¹ M_k 𝓕` and domain `H²` (`QM/Schrodinger/Kinetic`).
  Stage 3: Kato–Rellich (i) self-adjoint and (ii) essentially self-adjoint cases (`QM/Schrodinger/KatoRellich`); the
  abstract lower bound (iii) postponed (needs spectral calculus; Miguel 2026-11-30): bounded-below
  comes from Hardy as a form bound in stages 4–6.
  Stages 4–5: the Coulomb potential `c/|x|` is `T`-bounded with relative bound 0 on `Space d`, `d ≥ 3` (Hardy now holds on
  any space with an orthonormal basis); hydrogen-like atoms are essentially self-adjoint with domain `H²` and bounded
  below (`QM/Schrodinger/{Coulomb,Hydrogen}`). Stage 6: **Kato's theorem** for `N` particles with fixed nuclei and any
  real couplings, via finite sums of Coulomb-type terms (`QM/Schrodinger/Molecular`).
- E4 🟡 **HVZ theorem** ✅ 2026-12-02 (no symmetry): `σ_ess(H_N) = [E_{N-1}, ∞)` (`hvz`), with PhyslibAlpha's
  singular-sequence `essSpectrum`. **Zhislin** (`zhislin`) and **ground states of molecules** for `Σ Z_k > N - 1`
  (`molecule_ground_state`, with the density properties in `molecule_ground_state_density`). Fermionic version and
  min–max ⬜. Proposal `hvz-ground-state-2026-12.md`.
- E5 ⬜ Lieb–Thirring, Lieb–Oxford, Thomas–Fermi (connects to the Lieb–Oxford project).
- E6 ⬜ Integration on spheres in ℝ³ (semiclassical-xc, A4++) → Mathlib.

### F. Research frontier (always keep one running)
- F1 🟡 Semiclassical expansion of exchange (`../semiclassical-xc/`): coefficients 7/81, 8/81, 10/81 reproduced (all known);
  ours: the exact t-representation, shape universality, a rigorous proof. Next: Tier 1 in Lean, paper proof of Tier 2.
- F2 ⬜ Lattice → continuum limits of HK/KS; thermodynamic limits.
- F3 ⬜ Pure-state v-representability fails on open sets of densities (the original conjecture "generic densities are
  pure-state v-representable" is false; known from Penz–van Leeuwen 2021/2023). Formalize their criterion in the D4 Scope
  framework, with exact small examples (statements approved 2026-11-29; postponed; plan in §6.6).
- F4 E. Bright Wilson's argument: for a molecule the ground-state density determines the Hamiltonian directly
  (`N = ∫ρ`; nuclei at the cusps; `Z_k` from Kato's cusp condition), without the HK variational argument. Tier 1 ✅
  (`DFT/Continuum/Coulomb/Wilson`, blueprint `wilson.tex`), Tier 2 ⬜ unconditional (research scale). Plan in §6.8.

## 4. Next steps (as of 2026-11-30)

1. **Green's-function paper** (`docs/proposals/green-paper-plan-2026-11.md`): Miguel reviews the self-approved statements
   (§5g B4.9–B4.10 and L.1–L.3 of the Green's-function proposal); L = 6 distance fits or round trip only.
2. **C4** (Matsubara; KMS is in place).
3. **A6** done, including Kato's theorem and Steiner's density cusp (K1–K6). **F4 Tier 2** next if wanted (ground-state
   existence and `ρ(R_k) > 0` for ground states remain; differentiability off the nuclei is done).
4. **F3** (statements approved 2026-11-29, postponed): non-pure-state v-representability in `DFT/Scope`; **B5** after a
   literature check for an elementary proof of the Borland–Dennis inequality.
5. In parallel: semiclassical-xc Tier 1 (F1); offer E3 to Physlib; then E4 (min–max).

## 5. How we work

- **Morning (Miguel, ~15 min):** pick 1–3 blueprint nodes; write or approve the *statements* (the one step that cannot be
  delegated: proofs are machine-checked, definitions and statements are not).
- **Day (agents):** prove. Parallel agents work on independent nodes (one folder each, registered in `docs/LOCKS.md`);
  coordinate shared-host builds and run Lean checks in sequence (see the [build instructions](../README.md#building)).
- **Evening (Miguel, ~15 min):** read the statement diff, not the proof diff. Merge.
- **Weekly:** refactor and deduplicate; upstream candidates (`ForMathlib` → Mathlib, `QM` → PhyslibAlpha).
- **On each Physlib release:** bump the tag, rebuild, run all checks (`AGENTS.md` §6).
- **Monthly:** written summary; decide whether something is paper-worthy.

Quality controls: CI checks (`ARCHITECTURE.md`); a sanity theorem with a known value for every key definition; keep at least
one research-grade target alive (Track F); search Mathlib, Physlib and Zulip before starting a new area; small files with
minimal imports; the blueprint plus `README`, `ARCHITECTURE`, `AGENTS` and this roadmap must suffice for a newcomer.

## 6. Plans for open items

### 6.1 A4++ Spherical harmonics

Stages A–D were approved on 2026-11-26 and merged in `1ba5656`. The
[angular momentum blueprint](../blueprint/src/chapters/angular_momentum.tex) gives the statements and proofs.

| Stage | Proved | Lean module |
|---|---|---|
| A ✅ | Surface area 4π, injectivity of restriction on homogeneous polynomials, dimension 2ℓ + 1 | [Restriction](../QM/AngularMomentum/SphericalHarmonics/Restriction.lean) |
| B ✅ | Orthogonality for different ℓ or magnetic quantum numbers m | [Orthogonality](../QM/AngularMomentum/SphericalHarmonics/Orthogonality.lean) |
| C ✅ | Normalized Condon–Shortley harmonics, ladder identities, spherical-coordinate formula and orthonormality | [Explicit](../QM/AngularMomentum/SphericalHarmonics/Explicit.lean) |
| D ✅ | Fischer decomposition and the explicit harmonics as a Hilbert basis of L²(S²) | [Fischer](../ForMathlib/Algebra/MvPolynomial/Fischer.lean), [Completeness](../QM/AngularMomentum/SphericalHarmonics/Completeness.lean) |

Stage E, the addition theorem, is a proposed follow-up awaiting approval.

### 6.2 A6 Kato cusp conditions
- Tier 1: `u ∈ C²[0, ∞)` solving `-(1/2μ)(u'' + 2u'/r) + (q/r) u = E u` for `r > 0` has `u'(0) = μ q u(0)` (nuclear cusp
  `μ = 1`, `q = -Z`; electron–electron `μ = ½`, `q = 1`).
- Tier 2: `e^{-Zr}` satisfies the nuclear cusp; the spherical-average form reduces to Tier 1.
- Tier 3: Kato's theorem (1957) for N-electron Coulomb eigenfunctions; needs elliptic regularity, sphere integrals (E6,
  A4++) and the Coulomb domain (E3). Research scale, possibly with Physlib.

### 6.3 A7 Sturm oscillation (statements in `sturm.tex`, approved 2026-11-29)
In 1D the eigenvalues are simple and the n-th eigenfunction has exactly n nodes (in higher dimensions only Courant's bound).
- Tier 1 ✅ (`ForMathlib/LinearAlgebra/Matrix/Jacobi`, `DFT/Lattice/Basic/Chain`): a Jacobi matrix with negative off-diagonal entries has simple eigenvalues, and its n-th
  eigenvector has nonzero end entries and exactly n sign changes (Sturm sequences of leading minors). Also gives the nodal
  structure of the lattice chain.
- Tier 2 ✅ (`ForMathlib/Analysis/SturmLiouville/{Prufer,Oscillation}`): `-ψ'' + Wψ = Eψ` on `[0, 1]`, Dirichlet, `W`
  continuous: simplicity, interlacing zeros (for any two eigenvalues `E < E'`), the n-th eigenfunction has exactly n simple
  zeros in `(0, 1)`. The Prüfer angle is defined as the solution of its own Lipschitz ODE; the polar form is recovered
  afterwards, so no argument lifting is needed. Positivity of the ground state is the case n = 0 (no zero in `(0, 1)`) and
  is not stated separately.
- Tier 3 (optional): Courant's nodal theorem on `H¹₀(0, 1)`.

### 6.4 B5 Borland–Dennis and pinning (proposal)
For `∧³ℂ⁶` the natural occupations satisfy `λ₁ + λ₆ = λ₂ + λ₅ = λ₃ + λ₄ = 1` and `λ₄ ≤ λ₅ + λ₆`: the first formalized
generalized Pauli constraint and the model case `B_p ≠ B_e` for RDMFT (D4). Equalities from a normal form via mode rotations;
the inequality needs an elementary proof (literature check first: Borland–Dennis 1972, Ruskai 2007; Klyachko's route is out
of reach). Follow-up: pinning and quasipinning (Schilling, Gross, Christandl, PRL 2013): saturation `λ₄ = λ₅ + λ₆` forces `Ψ`
into the span of `|123⟩, |145⟩, |246⟩` (kernel of `n̂₅ + n̂₆ − n̂₄`), with a stability estimate near saturation.

### 6.5 C7 Representability of the Green's function
Plan, statements and approval log: `git show d152c4d:docs/proposals/green-representability-2026-11.md` (done; deleted). Open items are
listed under C7 in §3. Trap that remains relevant: do not impose removal poles below addition poles (that is convexity
of `E(N)`, false in general; the 4-site Hubbard ring with pair binding is a counterexample, `numerics/green/green_fixed_w_gap.py`).

### 6.6 F3 Non-pure-state v-representable densities
The original conjecture (generic `H₀`: every interior density is pure-state v-representable outside a null set) is **false**.
Numerics (2026-11-29, small lattices M ≤ 6) and the literature agree:
- Penz, van Leeuwen, J. Chem. Phys. 155, 244111 (2021), Sec. VI.C/E: the triangle (two fermions) and the cuboctahedron
  (two fermions, 3-fold degeneracy, real `H₀`, complex states) as examples; Perron–Frobenius cases (one particle with
  `h_ij ≤ 0`, chains) are fine.
- Penz, van Leeuwen, Quantum 7, 918 (2023): degeneracy regions `D_R ⊆ D_C ⊆ D` (real pure, complex pure, ensemble);
  Lemma 6 / Cor. 7: real `H₀`, degeneracy `g ≥ 3` and injective density map on the ground space (`κ = 0`) ⇒ the central
  density and a neighbourhood *within the degeneracy region* are not pure-state v-representable. Degeneracy regions of
  one class fill the full density dimension (their Eq. 32; Ullrich–Kohn 2002 corrected).
Which degeneracy is needed depends on the field of states and of `H₀`: real states (our `latticeScope`) fail already at
`g = 2` (two fermions on the triangle, `ρ = (2/3, 2/3, 2/3)`); complex `H₀` with complex states at `g = 2` (M = 4, N = 1);
real `H₀` with complex states needs `g ≥ 3`. Scripts and data of the numerics: `numerics/f3/`, `numerics/f3/data/`.
Statements (**approved 2026-11-29**, Lean names proposed), `S : Scope 𝕜 d m`, ground space of `S.ham v` with orthonormal
basis `Φ : Fin g → (d → 𝕜)`, `gsDens Φ i k l = ⟨Φ k, B_i Φ l⟩`, `D(v) = dens '' {Γ | IsEnsGS v Γ}`:
- F3.1 `IsPureVRep ρ := ∃ v ψ, IsGS v ψ ∧ densPure ψ = ρ`; `IsEnsVRep` with `IsEnsGS`, `dens`.
- F3.2 `IsEnsGS v Γ → IsGS v' ψ → densPure ψ = dens Γ → IsGS v ψ`.
- F3.3 (any `𝕜`) `g ≥ 2` and `A ↦ (i ↦ Re tr(A · gsDens Φ i))` injective on Hermitian `g × g` matrices ⇒ the central
  density `ρ̄ = (1/g) Σ_k densPure (Φ k)` is ensemble but not pure-state v-representable, and `∃ ε > 0` such that no
  `ρ ∈ D(v)` with `‖ρ − ρ̄‖ < ε` is pure-state v-representable.
- F3.4 (`𝕜 = ℂ`, `B_i` and `Φ k` real) `g ≥ 3` and injective on real symmetric matrices ⇒ the same (Penz–van Leeuwen Cor. 7).
- F3.5 instances: (a) triangle, two fermions, `latticeScope` (real states), `ρ* = (2/3, 2/3, 2/3)` and an open set of the
  density plane; (b) M = 4, N = 1, complex Gaussian-integer `H₀`, an open set; (c) the cuboctahedron (Penz–van Leeuwen 2021
  Sec. VI.E) as an instance of F3.4.
Note: Penz–van Leeuwen's neighbourhood is within `D(v)`; (a) and (b) have full-dimensional `D(0)`, so they give open sets
of the density domain.


### 6.7 E3 Self-adjointness of Schrödinger operators
Statements: `blueprint/src/chapters/qm_continuum.tex` (approved 2026-11-30). Uses reviewed Physlib only: unbounded
operators and `isSelfAdjoint_of_range_eq_top`, `SpaceDHilbertSpace`, the L² Fourier unitary, `SobolevSubmodule`,
`mulOperator`, `SpaceDQuantumSystem.hamiltonianOperator` (Schwartz domain). Stages, each a separate file:
1. **Hardy** (`ForMathlib/Analysis/Hardy`, Mathlib candidate), any `d ≥ 3`: regularize `x/(|x|²+ε²)`, integrate by parts
   against `|f|²`, Cauchy–Schwarz, let `ε → 0` (monotone convergence).
2. **Kinetic energy** (`QM/Schrodinger/Kinetic`): `p² = 𝓕⁻¹ M 𝓕` on Schwartz; the multiplication operator is
   self-adjoint (Physlib), Schwartz is a core for it (Fourier maps Schwartz onto Schwartz), domain `H²`.
3. **Kato–Rellich** (`QM/Schrodinger/KatoRellich`), abstract: `‖B(A ± iμ)⁻¹‖ ≤ a + b/μ < 1` for large `μ`, Neumann
   series, `isSelfAdjoint_of_range_eq_top`. Physlib candidate.
4. **Coulomb** (`QM/Schrodinger/Coulomb`): Hardy + `‖∇ψ‖² = ⟨ψ, −Δψ⟩ ≤ ‖ψ‖‖Δψ‖` gives relative bound 0; hydrogen.
5. **Molecules** (`QM/Schrodinger/Molecular`): Hardy in the coordinate `x_i − R` or `(x_i − x_j)/√2` after an orthogonal
   change of variables on `ℝ^{3N}`; sum of relative bounds. The main risk is bookkeeping between Physlib's `Space d`
   and `ℝ^{3N} = (ℝ³)^N`.
Then: E4 (min–max; HVZ later) and the continuum DFT chapters (Lieb's functional needs `H` self-adjoint and bounded below).

### 6.8 F4 Wilson's argument
The constructive counterpart of HK for Coulomb systems (E. B. Wilson, reported by Handy). Builds on E3 (the molecular
Hamiltonian is self-adjoint on `H²`, `QM/Schrodinger/Molecular`).
- **Tier 1 (conditional).** Hypotheses on a density `ρ ≥ 0` on `ℝ³`: smooth away from a finite set `{R_k}`; at each
  `R_k`, `ρ(R_k) > 0` and the spherical average satisfies the cusp condition `∂_r ρ̄(R_k) = -2 Z_k ρ(R_k)` with
  `Z_k > 0`. Conclusion: `ρ` determines `N = ∫ρ`, the set `{R_k}` (the points where `ρ` is not differentiable) and the
  `Z_k`, hence the molecular Hamiltonian. Cheap; makes the analytic input explicit.
- **Tier 2 (unconditional).** Discharge the hypotheses for ground states of `molecularHamiltonian`: existence of a
  ground state (Zhislin, needs HVZ, E4); the cusp condition for the density (Kato 1957, Steiner 1963; ✅ 2026-12-01,
  `steiner_cusp`); real analyticity of `ρ` away from the nuclei (Fournais–Hoffmann-Ostenhof–Hoffmann-Ostenhof–
  Sørensen 2004); strict positivity of `ρ` at the nuclei. Research scale, possibly with Physlib.
Statements go into the blueprint (pending approval) before any Lean work.

## Log
- 2026-11-25: roadmap written; Physlib inspected. Decisions (Miguel): depend on Physlib; QM inside lean_dft as a second
  library. Reorganization: libraries ForMathlib ← QM ← DFT, layered folders, CI checks, ARCHITECTURE, AGENTS, MODULES,
  MAIN_RESULTS.
- 2026-11-26: roadmap moved into the repository. A1–A5, A4+, B1, B2 done; C1 for eigenstates. B3 statements approved and B3
  done. Items A4++ (approved), A6, B3+, B5, C7, D4 (approved), F3 added.
- 2026-11-27: B3+ done; A7 added (statements pending approval). D5 done (Corso). D4 stages 1–2 done in `DFT/Scope`, with
  lattice, RDMFT and spin-chain instances; the lattice Kohn–Sham existence proofs rebuilt on the framework (−480 lines,
  weaker hypotheses; `ks_potential_exists(_interior)` generalised with approval). Roadmap reorganised. D4 stage 3 done
  (reduction, purification, Bloch, double qubit): D4 complete.
- 2026-11-29: C7 made concrete: representability of G in one- and two-mode models (one-point model, Hubbard atom),
  `docs/proposals/green-representability-2026-11.md`, statements approved (now deleted, see C7). B4 moved first; its statements are in
  `docs/proposals/b4-gibbs-2026-11.md` (pending approval; deleted when done, see B4).
- 2026-11-29: A7 statements approved. A7 Tier 1 done: Jacobi matrices have simple spectrum, nonzero end entries, and the
  `k`-th eigenvector has `k` sign changes (`Matrix.IsJacobi`); the open-chain Hamiltonian is Jacobi.
- 2026-11-29: A7 Tier 2 done (Sturm–Liouville on `[0, 1]` via the Prüfer angle). F3 rewritten (the conjecture is false),
  statements approved, postponed. C2 done (Herglotz, high-frequency limit, second moment). C7: the whole
  Green's-function proposal done (two modes, branches, fixed interaction, Hubbard dimer, uniqueness beyond the gap,
  numerics). B4 statements approved; B4 in ensemble form done with the thermal uniqueness theorem (B4.9–B4.10) and the
  local Green's function (L.1–L.3), both self-approved under Miguel's instruction. Consolidation proposal complete
  (deleted 2026-11-30; `git show d152c4d:docs/proposals/consolidation-2026-11.md`).
  D6 done: the Sobolev inverse problem of TDDFT on the torus (arXiv:2611.22942, Theorem 2.6; Stefano Pittalis).
- 2026-11-30: Green's-function work merged into `main`; paper plan written (`green-paper-plan-2026-11.md`); `QM/Green`
  cleaned up (shared `Residue` and `Vacuum` modules); the finished Green's-function and consolidation proposals deleted. D7 done: current representability on an interacting quantum ring
  (Stefano Pittalis); torus modules renamed by result and reusable parts moved to `ForMathlib` and `QM/ManyBody/Torus`.
- 2026-11-30: B4 done (Gibbs states, T → 0 limit, KMS, variational principle, Peierls–Bogoliubov; the Green's function of
  a Gibbs state and its T → 0 limit); B4 proposal deleted. C1 done: greater, lesser, advanced and time-ordered
  Green's functions (`QM/Green/RealTime`).
- 2026-11-30: E1 and E2 found proved in PhyslibAlpha (unbounded spectral theorem, Stone); marked done upstream. E3
  statements proposed and approved (`qm_continuum.tex`: Hardy, kinetic energy, Kato–Rellich, Coulomb, hydrogen, Kato's theorem).
- 2026-11-30: E3 done: Hardy (any finite-dimensional space, partial coordinates), the kinetic energy is essentially
  self-adjoint with domain `H²`, Kato–Rellich (i)–(ii), hydrogen-like atoms, Kato's theorem for molecules
  (`QM/Schrodinger`). Kato–Rellich (iii) postponed.
- 2026-11-30: F4 added (E. Bright Wilson's argument; tiers in §6.8). Hardy and Kato's theorem added to the main results.
- 2026-11-30: A6 done (Tiers 1–3; regularity theorem stated, not proved) and F4 Tier 1 done (Wilson's argument, with the
  hydrogen density as example). Radial cusp corrected to `u'(0) = μ q u(0)`. Kato (1957) read: Theorem IIb, eq. (2.13).
- 2026-12-01: Kato regularity K1–K5 done: cut-off Jastrow gauge, Bessel kernel, Young/bootstrap/Hölder, weak solutions,
  C¹ from continuous weak gradients, and Kato's theorem (regularity and cusp conditions) for every molecular eigenfunction.
  K6 (Steiner's density cusp) not started.
- 2026-12-01: K6 done (approved by Miguel, K6.0 in weighted form). Weighted Young bootstrap gives a uniform local bound
  for the gauged eigenfunction; cusps survive integration over the other electrons; `steiner_cusp` for every `H²`
  eigenfunction with distinct nuclei, with no decay hypothesis. The density is the marginal of `|ψ|²`
  (`integral_mul_oneDensity`, `∫ρ = N∫|ψ|²`).
- 2026-12-01: D1 done (approved by Miguel): `ρ` is differentiable off the nuclei (`steiner_density`). Positivity of
  `ρ(R_k)` is false for general eigenfunctions (hydrogen 2p) and is deferred to the ground-state work (HVZ/Zhislin).
- 2026-12-02: HVZ done without symmetry (H1–H7, F1–F3): variational lower bound with a geometric partition, local
  compactness via the integrable Bessel kernel (no Rellich–Kondrachov), ground states from approximate eigenvectors
  (no lower semicontinuity), Zhislin by induction, wave packets for the upper inclusion. The fermionic version
  (antisymmetric subspace, antisymmetrised Zhislin trial function) stays on the roadmap, to be picked up later.
- 2026-12-03: C3 Galitskii–Migdal formula proved for finite one- and two-body Hamiltonians from the occupied Lehmann weights.
- 2026-12-03: C5 exchange and GW functional derivatives proved on a finite grid with the complex bilinear trace pairing.
- 2026-12-03: C7 exact fixed-interaction minimum principle proved for gapped pure ground-state Green's functions.
- 2026-12-03: C3 complete. Koopmans’ theorem and the quasiparticle pole criterion proved, including degenerate transitions.
- 2026-12-03: Verified the merged A4++ spherical-harmonics proofs against stages A–D and marked the track complete.
