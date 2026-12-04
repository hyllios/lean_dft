# Research roadmap

**Updated 2026-12-03.** Track A is complete through Courant’s nodal domain theorem on the interval. B5 is complete, including pinning and quasipinning for strictly ordered natural occupations. C4 is complete for finite systems. The next continuum priority is F4 tier 2, strict positivity of the molecular density at a nucleus. The first paper-review item is C7, representability of the one-body Green’s function. [C4 specification](../SPEC.md) · [C7 paper plan](proposals/green-paper-plan-2026-11.md)

## 1. Track overview

✅ Complete · 🟡 Partly proved · ⬜ Open. A completed tier can have an optional follow-up.

| Track | ✅ Complete | 🟡 Partly proved | ⬜ Open or proposed |
|---|---|---|---|
| [A · Quantum mechanics](#track-a) | A1–A7, including A4+, all five stages of A4++ and all three tiers of A7. | | |
| [B · Finite-mode many-body theory](#track-b) | B1–B5, including B3+, the Borland–Dennis occupation characterization and pinning. | B6 generalized Pauli constraints | |
| [C · Green’s functions](#track-c) | C1–C4, C7 thermal inverse stability and round-trip test | C5 exchange and GW derivatives, C7 representability | C6 two-particle response, C8 finite-pole reconstruction |
| [D · Density-functional theory](#track-d) | D0, D4–D7 | | D1 adiabatic connection, D2 Sham–Schlüter, D3 RDMFT, [D8–D10 periodic systems](#plan-periodic) |
| [E · Continuum operator theory](#track-e) | E1–E2 upstream in PhyslibAlpha, E3 in this project | E4 HVZ and molecular ground states | E5 inequalities and Thomas–Fermi, E6 sphere integration |
| [F · Research frontier](#track-f) | F3 pure-state v-representability | F1 semiclassical exchange, F4 Wilson’s argument | F2 continuum and thermodynamic limits, F5 ring flux |
| [G · Superconductivity and electron–phonon theory](#track-g) | | | G1–G4 pairing, order and coupling; G5–G8 vertex corrections, gap equations and infrared limits |

[Priorities](#2-priorities) · [Detailed plans](#6-detailed-plans-and-proof-notes) · [Milestone log](#milestone-log) · [Main results in Lean](MAIN_RESULTS.md)

## 2. Priorities

| Item | Next action |
|---|---|
| 1 · C7 paper | Miguel reviews thermal uniqueness (B4.9–B4.10) and the local Green’s function (L.1–L.3). Decide between distance fits at L = 6 and the round-trip test alone. [Paper plan](proposals/green-paper-plan-2026-11.md) |
| 2 · F4 tier 2 | For the molecular ground states covered by E4, prove strict positivity of the density at each nucleus to apply Wilson’s reconstruction. [Ground-state density theorem](../QM/Schrodinger/HVZGround.lean) · [Wilson plan](#plan-f4) |
| 3 · Parallel research | Formalize F1 tier 1, offer E3 to Physlib, and pursue min–max in E4. [HVZ and ground-state plan](proposals/hvz-ground-state-2026-12.md) |

## 3. Research tracks

<a id="track-a"></a>

### A. Quantum mechanics

The finite-dimensional theory covers states, evolution, spin and angular momentum. A6 and A7 extend to continuum cusp and oscillation results.

**A7 is complete.** For the weak Dirichlet problem on the unit interval, the eigenfunction at index n has at most n + 1 nodal domains. [Oscillation plan](#plan-a7)

<details>
<summary>Completed results and sources · A1–A7</summary>

- **A1** ✅ States, observables, Born rule, uncertainty (Physlib; bridge `QM/Finite/States`, sanity theorem `QM/Finite/Qubit`).
- **A2** ✅ Time evolution, Ehrenfest, propagator, adiabatic theorem (`QM/Finite/{Evolution,Propagator,Adiabatic,Riesz}`).
- **A3** ✅ Schmidt decomposition, natural orbitals.
- **A4** ✅ N spins ½, su(2) ladder theorem. A4+ ✅ angular momentum: spin-j, coupling, Clebsch–Gordan, Racah, 3j/6j/9j,
  Biedenharn–Elliott, orbital `L` on harmonic polynomials, bridge to Physlib's `𝐋` (`QM/AngularMomentum`).
- **A4++** ✅ Spherical harmonics. Stages A–E give restriction to the sphere, orthogonality, explicit normalized
  harmonics, completeness in L²(S²) and the two-point addition theorem (`QM/AngularMomentum/SphericalHarmonics`, §6.1).
- **A5** ✅ Ground states, configurations, Slater determinants, (anti)symmetrizers.
- **A6** ✅ Kato cusp conditions (plan in §6.2; blueprint `qm_cusp.tex`). Tier 1 radial cusp `u'(0) = μ q u(0)`
  (`ForMathlib/Analysis/ODE/RadialCusp`); Tier 2 spherical averages, `(Δψ)‾ = ψ̄'' + (d-1)/r ψ̄'`, the 3D cusp at a
  Coulomb centre and hydrogen (`ForMathlib/Analysis/{SphericalAverage,SphericalLaplacian,RadialLaplacian}`,
  `QM/Schrodinger/Cusp`); Tier 3 Jastrow factor, `½ΔF = V`, the gauge `ψ = e^F φ` and Kato's nuclear and
  electron–electron cusps from the factorisation (`QM/Schrodinger/KatoCusp`). **Kato's theorem** for every `H²`
  eigenfunction (2026-12-01): `ψ = e^F φ'` with `φ' ∈ C¹` and Kato's cusp conditions at every two-particle coalescence
  (`QM/Schrodinger/{JastrowCut,CoulombNull,KatoRegularity,KatoGauge,KatoTheorem}`), via the cut-off gauge, the Bessel
  kernel and an L^p bootstrap (no Calderón–Zygmund; proposal `kato-regularity-2026-11.md`, K1–K5). **Steiner's density
  cusp** (K6, 2026-12-01): `ρ̄'(0⁺) = -2Z_k ρ(R_k)` for every eigenfunction, no decay hypothesis, and `ρ` is the
  marginal of `|ψ|²` (`QM/Schrodinger/{KatoLocal,DensityCusp,DensityMarginal,SteinerCusp}`).
- **A7** ✅ Sturm oscillation theorem (statements in `blueprint/src/chapters/sturm.tex`, **approved 2026-11-29**; plan in §6.3).
  Tier 1 ✅ Jacobi matrices (`ForMathlib/LinearAlgebra/Matrix/Jacobi`) and the open chain (`DFT/Lattice/Basic/Chain`).
  Tier 2 ✅ Sturm–Liouville on `[0, 1]` via the Prüfer angle (`ForMathlib/Analysis/SturmLiouville/{Prufer,Oscillation}`).
  Tier 3 ✅ Courant’s nodal domain bound for every weak eigenfunction in H¹₀(0, 1). [Lean proof](../ForMathlib/Analysis/SturmLiouville/Courant.lean)

</details>

<a id="track-b"></a>

### B. Finite-mode many-body theory

Finite Fock space, reduced density matrices, Hartree–Fock and Gibbs states.

- **B5 ✅ Borland–Dennis and pinning.** The occupation characterization includes degeneracies. In strictly ordered natural orbitals, equality forces support on `123, 145, 246`. Away from equality, the occupation deficit divided by the middle gap bounds the weight outside those determinants. [Lean theorems](../QM/ManyBody/Klyachko/BorlandDennis.lean) · [Proof and degeneracy example](#plan-b5)
- **B6 🟡 Generalized Pauli constraints.** For each particle and orbital count, finitely many rational inequalities describe the candidate spectra. The full equivalence holds at full filling and for every positive filling in up to three orbitals. Both directions also hold for one or two fermions in every orbital dimension that accommodates them. [One-fermion equivalence](../QM/ManyBody/Klyachko/OneFermionCriterion.lean) · [Two-fermion equivalence](../QM/ManyBody/Klyachko/TwoFermionNecessity.lean) · [Three-orbital theorem](../QM/ManyBody/Klyachko/ThreeModes.lean) · [Finite inequalities](../QM/ManyBody/Klyachko/FiniteTests.lean) · [Lean criterion](../QM/ManyBody/Klyachko/Criterion.lean) · [Altunbulak–Klyachko, Theorems 2 and 5](https://arxiv.org/pdf/0802.0918#page=10)
  - **Necessity.** At every filling, the natural occupations of a Slater determinant satisfy every Schubert test, in any orbital basis. [Slater theorem](../QM/ManyBody/Klyachko/SlaterTests.lean) The flag rank and support conditions imply each inequality. The largest-weight bound holds for every one-body permutation, and the second-weight bound is proved for the swap of orbitals N and N+1. For two fermions, a nonzero Schubert coefficient bounds the weight of each consecutive orbital pair after a permutation obtained by deleting swaps. Every positive occupation level has even multiplicity, so these pair bounds imply the test for the full spectrum. [Multiplicity proof](../QM/ManyBody/Klyachko/TwoFermionMultiplicity.lean) In general, flag existence from a nonzero Schubert coefficient remains open. [Flag inequalities](../QM/ManyBody/Klyachko/Flags.lean) · [Occupation bounds](../QM/ManyBody/OccupationTail.lean)
  - **Sufficiency.** Every admissible real spectrum is a limit of admissible rational spectra at the same filling. Compactness reduces the open construction to those rational spectra. For one fermion, reversing the orbital and determinant orders gives $\sum_{i=0}^{d-1} i\,n_i\le 0$, so positivity and trace one force $(1,0,\ldots,0)$. For two fermions and any number of orbitals, the Schubert tests bound the sum of the odd-position occupations by one. Ordering and trace two then force equal adjacent pairs and a zero last occupation in odd dimension. A superposition of disjoint orbital pairs realizes the spectrum. [Two-fermion Schubert bound](../QM/ManyBody/Klyachko/TwoFermionCriterion.lean) · [Realizing state](../QM/ManyBody/Klyachko/TwoFermions.lean) · [Pure-state construction](../QM/ManyBody/SeparatedConfigurations.lean)

<details>
<summary>Completed results and sources · B1–B4</summary>

- **B1** ✅ Fock space with Jordan–Wigner signs, CAR, number operator, particle–hole, bridges to the lattice and spin code.
- **B2** ✅ One-body operators, 1-RDM conditions, density N-representability, 2-RDM (P, Q, G), mode rotations, Coleman.
- **B3** ✅ Slater states and Wick's theorem (`QuasiFree`), mixed quasi-free states (`QuasiFreeMixed`), Hartree–Fock and Lieb's
  variational principle (`HartreeFock`). Conventions: `γ_ij = ⟨c_i† c_j⟩`, `D_ij,kl = ⟨c_i† c_j† c_l c_k⟩`.
- **B3+** ✅ No unfilled shells in Hartree–Fock (Bach–Lieb–Loss–Solovej), HF equations (`HartreeFockAufbau`).
- **B4** ✅ Gibbs states (statements approved 2026-11-29; proposal deleted when done,
  `git show d152c4d:docs/proposals/b4-gibbs-2026-11.md`). For any Hermitian matrix `K` (Physlib candidates):
  `QM/Finite/Gibbs` (Gibbs state, `Z > 0`, positivity, Physlib `MState`, the ensemble form in every eigenbasis, the
  T → 0 limit `Q / Tr Q`); `QM/Finite/KMS` (complex-time Heisenberg picture, KMS identity, analyticity, KMS characterizes
  the Gibbs state); `QM/Finite/GibbsVariational` (Gibbs variational principle with its equality case, the identity
  `Tr(ρK) − S/β − F = D(ρ‖ρ_β)/β` with Physlib's entropies, Peierls–Bogoliubov). The uniqueness uses Peierls–Jensen with
  its equality case instead of the strict Klein inequality, which Physlib lacks (the strict Klein inequality for Gibbs
  states follows). Fock space (`QM/Green/GibbsState`): the Gibbs state of `H − μN` is the `gibbsWeight` ensemble of
  `QM/Green/Thermal`, which also proves B4.9–B4.10 (thermal uniqueness). For Hermitian, number-conserving `H`,
  the canonical matrix `gibbsN` commutes with `H`, and `gibbsNState` gives the corresponding Physlib mixed state
  for every `N ≤ M`. [Canonical Gibbs proofs](../QM/Green/GibbsState.lean)

</details>

<a id="track-c"></a>

### C. Green’s functions and response

C1–C3 have approved statements (2026-11-26) and proofs for finite systems. [Green’s-function modules](../QM/Green/)

- **C4 ✅ Finite-dimensional Matsubara formalism.** KMS gives the thermal boundary condition and equal-time jump. The nonzero-frequency Lehmann formula gives the high-frequency tail and the symmetric fermionic sum. For a number-conserving Fock Hamiltonian, the positive fermionic frequencies satisfy `Gᴹ(iωₙ) = Gᴿ(μ + iωₙ)`. [Finite-system proofs](../QM/Finite/Matsubara.lean) · [Retarded-function identity](../QM/Green/Matsubara.lean) · [Specification](../SPEC.md)
- **C5 🟡 Perturbation theory.** Finite-grid derivatives of exchange Φ[G] and GW Ψ[G,W] give the exchange and GW self-energies and bubble polarization. The next step is a convergent small-coupling expansion and first- and second-order Feynman rules. Luttinger–Ward / Baym–Kadanoff stationarity of the two-variable grand potential at self-consistency comes later. [Proved variational derivatives](../QM/Green/Variational.lean)
- **C6 ⬜ Two-particle response.** Two-particle Green’s functions, the Kubo formula, the f-sum rule and fluctuation–dissipation.
- **C7 🟡 Representability.** In the even bosonic quartic model with positive quadratic and quartic coefficients, normalization and nonnegative moments select a unique solution of the recurrence. Zero-temperature uniqueness without a gap, sufficient conditions beyond two modes and the fermionic part of R6 remain open. [Paper-to-Lean guide](papers/green-representability.md) · [Representability plan and quartic results](#plan-c7)

  - **✅ Thermal round-trip test.** On a normalized finite Lehmann spectrum, the candidate is representable exactly when the reconstructed many-body Hamiltonian is Hermitian and its Gibbs Green’s function reproduces the candidate throughout the upper half-plane. A discrepancy at one frequency rules out every one-body Hamiltonian at the specified V, β and μ. [Round-trip theorem](../QM/Green/ThermalStability.lean)
  - **✅ Thermal inverse stability.** At fixed interaction, inverse temperature β and chemical potential, the integrated difference of the cumulative Lehmann residues bounds the recovered density and one-body Hamiltonian. For spectral distance $D$, the density bound is $\beta D/4$ and the Hamiltonian bound is $(1+\beta C_V/4)D$, where $C_V$ is the maximum absolute row sum of the Hartree–Fock map. The two spectra may have different poles. Recovery of the spectra from noisy frequency samples is a separate inverse problem. [Thermal stability theorem](../QM/Green/ThermalStability.lean)

- **C8 ⬜ Proposed · Reconstructing Green’s functions from imaginary-frequency data.** For a scalar finite-pole Green’s function with known distinct real poles, prove that sufficiently many distinct Matsubara samples determine the residues by a Cauchy linear system. Then use C7’s residue and moment tests to reject unphysical fits on the Hubbard atom. Unknown poles and noisy samples are later questions. [Two-mode tests](../QM/Green/TwoModeComplete.lean) · [Research ideas](proposals/new-paper-ideas-2026-11.md)

<details>
<summary>Completed results and sources · C1–C3 and the proved parts of C7</summary>

- **C1** ✅ Retarded Green's function, Lehmann representation, spectral function for an eigenstate; ensembles, and the thermal
  (Gibbs-weight) Lehmann form (`QM/Green/Thermal`); the Green's function `greenState` of a density matrix, equal to the
  ensemble `G` for Gibbs states, and its T → 0 limit (`QM/Green/GibbsState`); sanity theorems: the Hubbard atom (`QM/Green/TwoMode`) and the
  Hubbard dimer at half filling (`QM/Green/HubbardDimer`); greater, lesser, advanced and time-ordered functions of any
  density matrix, their relations, `G^A = (G^R)†` for stationary states, and their Lehmann forms (`QM/Green/RealTime`).
- **C2** ✅ Self-energy via Dyson's equation; Herglotz property (`QM/Green/SelfEnergy`); HF self-energy of the exact γ as
  the large-|z| limit and the second moment `Σ = Σ_HF + Σ₂/z + o(1/z)` (`QM/Green/HighFrequency`), with
  `Σ₂ = K_V[γ, Γ] − Σ_HF²` positive semidefinite (`QM/Green/SecondMoment`).
- **C3** ✅ Galitskii–Migdal energy formula in a chemical-potential gap (`QM/Green/GalitskiiMigdal`).
  Koopmans’ frozen-orbital addition and removal energies (`QM/ManyBody/Koopmans`). Exact poles from nonzero
  adjacent-sector transition weights, and the quasiparticle equation at a finite self-energy limit
  (`QM/Green/Quasiparticle`).
- **C7** 🟡 Representability of the one-body Green's function (the proposal, all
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

</details>

<a id="track-d"></a>

### D. Density-functional theory

The existing proofs cover lattices, the interval ground-state problem, and time-dependent density and current on the torus. [Theorem index](MAIN_RESULTS.md)

- **D1** ⬜ Adiabatic connection and coupling-constant integration of E_xc (lattice); exact conditions (concavity, piecewise
  linearity in N for ensembles).
- **D2** ⬜ Sham–Schlüter equation (lattice); Kohn–Sham versus interacting response (Dyson-like equation with f_xc).
- **D3** ⬜ RDMFT ↔ quasi-free states (B3).
- **D8 ⬜ Proposed · Ground-state DFT on the ring.** Start with one-particle density inversion, then tackle many-particle ensemble v-representability and the noninteracting Kohn–Sham potential. [Milestones and hypotheses](#plan-periodic)
- **D9 ⬜ Proposed · Finite-temperature DFT on the ring.** At fixed particle number, relate the Gibbs density to the external potential modulo constants. [Thermal plan](#plan-periodic)
- **D10 ⬜ Proposed · Free fermions on higher-dimensional tori.** Use plane-wave occupations to compute the ground energy and density of a filled shell. [Periodic benchmarks](#plan-periodic)

<details>
<summary>Completed results and sources · D0 and D4–D7</summary>

- **D0** ✅ Lattice DFT (HK, generic HK, Kohn–Sham, TDDFT, RDMFT); continuum on a line (H¹₀, unique continuation, HK, Neumann
  walls, measure potentials).
- **D4** ✅ Unified framework for finite-dimensional functional theories (Wang, Liebert, Penz, Schilling, arXiv:2606.06676;
  statements approved 2026-11-26; blueprint chapter `unified`; code in `DFT/Scope`).
  Stage 1 ✅ ranges, functionals, Lieb duality, Hohenberg–Kohn, critical states, ensemble v-representability, abelian ranges;
  instances: lattice DFT (`latticeScope`; the lattice Kohn–Sham existence proofs now go through it), RDMFT (Coleman), spin
  chains. Stage 2 ✅ eigenstate v-representability (no non-redundancy needed), continuity of `F_e`.
  Stage 3 ✅ reduction of scope, purification (`F_p` of the purified scope is `F_e`), Bloch sphere and ball, double qubit
  (exact `F_p`, `F_e < F_p` at an interior point). Not covered: w-ensemble purification (§VII.C), Lie-algebra scopes and
  moment maps (§VIII), generalized Pauli constraints.
- **D5** ✅ Exact Kohn–Sham with Neumann walls and `H⁻¹` potentials (Corso's Theorems 2.12, 2.15, Lemma 6.2;
  `Line/GroundState/Neumann` and `Line/GroundState/KohnSham/Neumann`).
- **D6** ✅ TDDFT on the torus `[0, 1]^D`, `D ≤ 3`: the Sobolev inverse problem (Lauritsen–Lewin–Oldenburg, arXiv:2611.22942,
  Theorem 2.6 and Lemmas 3.2–3.13): local existence and uniqueness of the mean-zero potential for admissible density
  trajectories (`DFT.Continuum.Torus.TimeDependent.Density.inverse_problem_position_weak_spectral`; blueprint chapter `tddft_sobolev`).
  Contributed by Stefano Pittalis, who maintains D6 and D7.
- **D7** ✅ Current representability on an interacting quantum ring: a prescribed physical current is produced by a unique
  temporal vector potential on a short time interval (`DFT.Continuum.Torus.TimeDependent.Current.Ring.prescribedCurrent`,
  `Torus/TimeDependent/Current/Ring/Representability.lean`; operators and gauge transformations in `QM/ManyBody/Torus`). Contributed by
  Stefano Pittalis.

</details>

<a id="track-e"></a>

### E. Continuum operator theory

E1 and E2 were proved upstream in PhyslibAlpha. E3 and the proved part of E4 have Lean sources in this project.

- **E4 🟡 HVZ, Zhislin and molecular ground states.** Without exchange symmetry, `σ_ess(H_N) = [E_{N−1}, ∞)` and `Σ Z_k > N − 1` gives a molecular ground state with the stated density properties. The fermionic theorem and min–max remain open. [Proof and remaining work](proposals/hvz-ground-state-2026-12.md)
- **E5 ⬜** Lieb–Thirring, Lieb–Oxford and Thomas–Fermi, in connection with the Lieb–Oxford project.
- **E6 ⬜** Integration on spheres in ℝ³ for semiclassical exchange and spherical harmonics. Upstream target: Mathlib.

<details>
<summary>Completed results and sources · E1–E3</summary>

- **E1** ✅ upstream: spectral theorem for unbounded self-adjoint operators and functional calculus, proved in PhyslibAlpha
  (`PhyslibAlpha/ProbabilisticTheory/HilbertSpace/Unbounded`, Tom Ole Diem; checked 2026-11-30 at Physlib `7d98388`,
  standard axioms only): `unboundedSpectralTheorem` (Cayley transform; domain = finite second moment),
  `unboundedSpectralTheorem_of_essentiallySelfAdjoint`, `continuousCalculus`, `measurableSpectralIntegral_isSelfAdjoint`.
  Nothing to do here; we use it once it reaches reviewed Physlib.
- **E2** ✅ upstream: Stone's theorem in the same folder: `expUnitaryGroup` and its generator (`Flow/StoneAPI`), the converse
  `stoneCandidateGenerator_isEssentiallySelfAdjoint`, `stoneCandidateGenerator_reconstruction`; also Nelson's
  analytic-vector theorem and Weyl's criterion.
- **E3** ✅ Hardy inequality; Kato–Rellich; **self-adjointness of atomic and molecular Hamiltonians** (flagship, Kato's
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

</details>

<a id="track-f"></a>

### F. Research frontier

Keep at least one research-scale problem active.

- **F1 🟡 Semiclassical exchange.** The numerics reproduce the known coefficients 7/81, 8/81 and 10/81. The project contributes the exact t-representation, shape universality and a rigorous proof. Next are tier 1 in Lean and the paper proof of tier 2 (`../semiclassical-xc/`).
- **F2 ⬜ Limits.** First periodic benchmark: on an M-site ring of circumference one, prove that the discrete kinetic energy `4M² sin²(πk/M)` tends to `(2πk)²` for each fixed mode k. The fixed-volume continuum limit and the thermodynamic limit are separate milestones. The longer-term targets are HK and Kohn–Sham limits.
- **F3 ✅ Pure-state v-representability.** The two-fermion triangle and complex four-site model have open sets of ensemble-only ground-state densities in the particle-number hyperplane. On the cuboctahedron the uniform density and a neighbourhood within the degeneracy region are ensemble-only. [Criteria and three lattice proofs](#plan-f3)
- **F4 🟡 Wilson’s argument.** Tier 1 reconstructs the Coulomb Hamiltonian from a density satisfying the nuclear cusp and positivity hypotheses. Tier 2 would discharge the hypotheses for molecular ground states. [Conditional theorem](../DFT/Continuum/Coulomb/Wilson.lean) · [Tier 2 plan](#plan-f4)

- **F5 ⬜ Proposed · Equilibrium persistent current.** For one spinless particle on the unit ring with `H(φ) = (−i∂ₓ − 2πφ)²`, derive `E₀(φ) = 4π² minₘ (m − φ)²` over integer m. Prove unit flux periodicity and identify the ground-state current from the energy slope away from half-integer crossings, with the normalization fixed by H. The two crossing plane waves have equal density and opposite currents. [Ring gauge and kinetic energy](../QM/ManyBody/Torus/RingGaugeKinetic.lean)

<a id="track-g"></a>

### G. Superconductivity and electron–phonon theory

All eight items are proposed. **Start with G1.** The existing CAR matrices can already test a paired two-mode Hamiltonian exactly. G2 then gives a number-conserving test of pair order. G5–G8 require explicit approximation or limit hypotheses before their physical conclusions can be stated.

| ID | Topic | First Lean milestone |
|---|---|---|
| G1 | Nambu–Gor’kov space | Build the doubled particle–hole Green matrix for two paired modes and identify its normal and anomalous blocks. |
| G2 | Off-diagonal long-range order (ODLRO) | Compute the pair occupation in a finite, fixed-number η-pair state and prove its scaling at fixed filling. |
| G3 | Minimal coupling | Prove local gauge covariance of a finite lattice hopping Hamiltonian with Peierls phases. |
| G4 | Adiabatic approximation | Apply A2’s leakage bound to a slowly varying, gapped electronic Hamiltonian along a nuclear path. |
| G5 | Migdal’s theorem | Define the first electron–phonon vertex correction and specify the metallic scaling regime for a quantitative bound. |
| G6 | Eliashberg equations | Formulate the finite Matsubara gap and renormalization equations and derive the linearized pairing criterion. |
| G7 | Mermin–Wagner theorem | Prove the thermal Bogoliubov inequality in finite volume, then derive the infrared estimate for a short-range isotropic spin model. |
| G8 | Kohn–Luttinger mechanism | Exhibit an attractive angular-momentum component of the second-order Cooper vertex in a specified weakly repulsive model. |

[Dependencies, limits and primary papers](#plan-superconductivity)

## 4. Project scope and libraries

Two lanes run in parallel.

- **Fast lane: everything exact in finite dimensions** (finite Hilbert spaces, lattices, finitely many modes): the postulates of
  QM, angular momentum, Fock space and Wick's theorem, Green's functions and linear response, Hartree–Fock, RDMFT, lattice DFT
  and TDDFT. Provable today with Mathlib; this is where lean_dft gets its speed.
- **Slow lane: continuum operator theory** (unbounded spectral theorem, Stone, Kato–Rellich, Hardy, Coulomb self-adjointness,
  then Lieb–Thirring, Lieb–Oxford, Thomas–Fermi). Genuine analysis, reviewed upstream at human speed. **Physlib is building
  this lane**; we contribute there instead of duplicating it.

The lanes meet through **limit theorems** (lattice → continuum, finite volume → thermodynamic limit), each research-grade.

<details>
<summary>Libraries and upstream status at the recorded dependency revisions</summary>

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

</details>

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

## 6. Detailed plans and proof notes

<a id="plan-a4"></a>

### 6.1 A4++ Spherical harmonics

Stages A–D were approved on 2026-11-26 and merged in `1ba5656`. The
[angular momentum blueprint](../blueprint/src/chapters/angular_momentum.tex) gives the statements and proofs.

| Stage | Proved | Lean module |
|---|---|---|
| A ✅ | Surface area 4π, injectivity of restriction on homogeneous polynomials, dimension 2ℓ + 1 | [Restriction](../QM/AngularMomentum/SphericalHarmonics/Restriction.lean) |
| B ✅ | Orthogonality for different ℓ or magnetic quantum numbers m | [Orthogonality](../QM/AngularMomentum/SphericalHarmonics/Orthogonality.lean) |
| C ✅ | Normalized Condon–Shortley harmonics, ladder identities, spherical-coordinate formula and orthonormality | [Explicit](../QM/AngularMomentum/SphericalHarmonics/Explicit.lean) |
| D ✅ | Fischer decomposition and the explicit harmonics as a Hilbert basis of L²(S²) | [Fischer](../ForMathlib/Algebra/MvPolynomial/Fischer.lean), [Completeness](../QM/AngularMomentum/SphericalHarmonics/Completeness.lean) |
| E ✅ | Addition theorem for every degree and pair of unit directions, with factor (2ℓ + 1)/(4π) | [Addition](../QM/AngularMomentum/SphericalHarmonics/Addition.lean) |

<a id="plan-a6"></a>

### 6.2 A6 Kato cusp conditions

- Tier 1: `u ∈ C²[0, ∞)` solving `-(1/2μ)(u'' + 2u'/r) + (q/r) u = E u` for `r > 0` has `u'(0) = μ q u(0)` (nuclear cusp
  `μ = 1`, `q = -Z`; electron–electron `μ = ½`, `q = 1`).

- Tier 2: `e^{-Zr}` satisfies the nuclear cusp; the spherical-average form reduces to Tier 1.

- Tier 3: Kato’s theorem (1957) for N-electron Coulomb eigenfunctions, proved via the Jastrow gauge and elliptic regularity. K6 proves Steiner’s density cusp. [K1–K6 plan and proofs](proposals/kato-regularity-2026-11.md)

<a id="plan-a7"></a>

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

- Tier 3 ✅ Courant’s theorem on H¹₀(0, 1) for every continuous real potential. The weak equation gives a classical representative with the same values. Sturm oscillation counts its interior zeros, which separate the connected components of the nonzero set. With eigenvalues numbered from zero, the bound is n + 1. [Courant](../ForMathlib/Analysis/SturmLiouville/Courant.lean)

<a id="plan-b5"></a>

### 6.4 B5 Borland–Dennis and pinning

With occupations ordered as λ₁ ≥ ⋯ ≥ λ₆, every pure three-fermion state in six orbitals satisfies λ₁ + λ₆ = λ₂ + λ₅ = λ₃ + λ₄ = 1 and λ₄ ≤ λ₅ + λ₆.

- **Realization.** Ruskai gives a state on `123, 145, 246, 356` for every admissible spectrum. Any two of these determinants differ by two substitutions, so one-body interference terms vanish. The construction also works on the boundary of the occupation polytope. [Ruskai, §5](https://arxiv.org/pdf/0706.1855#page=6)
- **Occupation inequality (proved).** Project the state onto configurations drawn from the first four natural orbitals. Some nonzero orbital in their span annihilates this projection. Its occupation is at least λ₄, and the discarded weight is at most λ₅ + λ₆. This proof includes repeated eigenvalues. [Lean proof](../QM/ManyBody/Klyachko/BorlandDennis.lean)
- **Pair equalities (proved).** For a natural occupation λ, split the state according to whether its orbital is occupied. The two alternating matrices on the other five modes have a common kernel vector carrying occupation 1 − λ. Ordering and trace three give all three complementary pairs with multiplicity. [Lean proof](../QM/ManyBody/Klyachko/BorlandDennisPairing.lean) · [Ruskai’s natural-orbital proof, §3](https://arxiv.org/pdf/0706.1855#page=3)
- **Pinning and quasipinning (proved).** With strictly decreasing occupations, each determinant with nonzero amplitude contains one orbital from each complementary pair. The total squared amplitude outside `123, 145, 246` is at most $(\lambda_5+\lambda_6-\lambda_4)/(\lambda_3-\lambda_4)$, so equality in the occupation inequality forces all other amplitudes to vanish. [Lean proof](../QM/ManyBody/Klyachko/BorlandDennis.lean)
- **Degenerate middle occupations.** At λ₃ = λ₄ the basis choice matters. For example, take these three determinants with squared amplitudes 1/2, 1/3 and 1/6. Swapping orbitals 3 and 4 preserves the ordered diagonal density and moves all three amplitudes outside that list. [Schilling, §V B and Theorems 3–4](https://arxiv.org/pdf/1409.0019#page=8)

<a id="plan-c7"></a>

### 6.5 C7 Representability of the Green's function

Plan, statements and approval log: `git show d152c4d:docs/proposals/green-representability-2026-11.md` (done; deleted). Open items are
listed in [Track C](#track-c). Trap that remains relevant: do not impose removal poles below addition poles (that is convexity
of `E(N)`, false in general; the 4-site Hubbard ring with pair binding is a counterexample, `numerics/green/green_fixed_w_gap.py`).
The numerical search has found no counterexample to gapless uniqueness.

**R6, even bosonic quartic case ✅** For the real-line weight proportional to
$\exp(-a x^2/2-gx^4/4)$ with $a,g>0$, set $u_k=\langle x^{2k}\rangle$.
Integrating the derivative of $x^{2k+1}\exp(-a x^2/2-gx^4/4)$ gives
$g u_{k+2}+a u_{k+1}=(2k+1)u_k$. With $u_0=1$, every moment is affine in
$s=u_1$. Each condition $u_k\geq0$ therefore bounds $s$. At $a=g=1$, intersecting
these bounds through $k=256$ puts $s$ between 0.4679199165 and 0.4679199175
(rounded outwards). Independent integration gives 0.467919916974.

Testing $\langle p(x)^2\rangle\geq0$ gives shorter certificates for two nearby
candidate branches. Both evaluations below use the recurrence in exact arithmetic.

| Candidate $s$ | Polynomial $p(x)$ | $\langle p^2\rangle$ at $a=g=1$ |
|---|---|---|
| 0.467 | $x^7-10x^5+23x^3-11x$ | $16248s-7595=-898/125$ |
| 0.469 | $x^6-5x^4+5x^2-1$ | $495-1056s=-33/125$ |

Run `python3 numerics/green/quartic_moments.py` to reproduce the bounds, witnesses
and three quadrature comparisons. For every $a,g>0$, Lean proves that the normalized
real-line moments satisfy the recurrence and give its unique nonnegative solution.
Two distinct candidates would bound every partial sum of the harmonic series.
The fermionic integral remains open. [Lean proof](../QM/Green/QuarticMoments.lean) ·
[Exact certificates](../numerics/green/quartic_moments.py) · [Blueprint proof](../blueprint/src/chapters/qm_green.tex)

<a id="plan-f3"></a>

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

- F3.1 ✅ `IsPureVRep ρ := ∃ v ψ, IsGS v ψ ∧ densPure ψ = ρ`; `IsEnsVRep` with `IsEnsGS`, `dens`.

- F3.2 ✅ `IsEnsGS v Γ → IsGS v' ψ → densPure ψ = dens Γ → IsGS v ψ`.

- F3.3 ✅ (any `𝕜`) `g ≥ 2` and `A ↦ (i ↦ Re tr(A · gsDens Φ i))` injective on Hermitian `g × g` matrices ⇒ the central
  density `ρ̄ = (1/g) Σ_k densPure (Φ k)` is ensemble but not pure-state v-representable, and `∃ ε > 0` such that no
  `ρ ∈ D(v)` with `‖ρ − ρ̄‖ < ε` is pure-state v-representable.

- F3.4 ✅ (`𝕜 = ℂ`, `B_i` and `Φ k` real) `g ≥ 3` and injective on real symmetric matrices ⇒ the same (Penz–van Leeuwen Cor. 7).

- **F3.5 ✅ Lattice instances.** The real two-fermion triangle has an excluded neighbourhood of $(2/3,2/3,2/3)$ in the plane $\sum_i \rho_i=2$. The one-particle complex four-site model with Gaussian-integer hopping has an excluded neighbourhood of $(1/4,1/4,3/8,1/8)$ in $\sum_i \rho_i=1$. Every density in these neighbourhoods is ensemble v-representable. [Triangle](../DFT/Lattice/Degeneracy/Triangle.lean) · [Four sites](../DFT/Lattice/Degeneracy/FourSites.lean)
- On the cuboctahedral graph Laplacian, two complex spinless fermions have a threefold ground space. The equal-weight ensemble has density $1/6$ on all twelve sites. F3.4 excludes pure representatives there and nearby within the zero-potential degeneracy region. [Graph spectrum](../DFT/Lattice/Degeneracy/CuboctahedronOrbitals.lean) · [Two-fermion theorem](../DFT/Lattice/Degeneracy/Cuboctahedron.lean) · [Penz and van Leeuwen, §VI.E](https://arxiv.org/pdf/2106.15370#page=21)


<a id="plan-e3"></a>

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
E3 supplies the self-adjointness and lower bound needed by continuum DFT. E4 has since proved HVZ without exchange symmetry. Min–max remains open.

<a id="plan-f4"></a>

### 6.8 F4 Wilson's argument

The constructive counterpart of HK for Coulomb systems (E. B. Wilson, reported by Handy). Builds on E3 (the molecular
Hamiltonian is self-adjoint on `H²`, `QM/Schrodinger/Molecular`).

- **Tier 1 (conditional).** Hypotheses on a density `ρ ≥ 0` on `ℝ³`: smooth away from a finite set `{R_k}`; at each
  `R_k`, `ρ(R_k) > 0` and the spherical average satisfies the cusp condition `∂_r ρ̄(R_k) = -2 Z_k ρ(R_k)` with
  `Z_k > 0`. Conclusion: `ρ` determines `N = ∫ρ`, the set `{R_k}` (the points where `ρ` is not differentiable) and the
  `Z_k`, hence the molecular Hamiltonian. Cheap; makes the analytic input explicit.

- **Tier 2 (unconditional reconstruction).** For distinct nuclei and `Σ Z_k > N − 1`, E4 gives a normalized ground state without exchange symmetry. Its density integrates to N, is differentiable away from the nuclei and satisfies Steiner’s cusp. For this class the missing hypothesis is strict positivity at every nucleus. Real analyticity away from the nuclei (Fournais–Hoffmann-Ostenhof–Hoffmann-Ostenhof–Sørensen, 2004) is a stronger regularity question. The fermionic ground-state theorem remains open in E4. [Ground-state density](../QM/Schrodinger/HVZGround.lean) · [Wilson hypotheses](../DFT/Continuum/Coulomb/Wilson.lean)

Statements go into the blueprint (pending approval) before any Lean work.

<a id="plan-periodic"></a>

### 6.9 Proposed periodic systems

**Start with D8 on the unit ring.** It uses the project’s periodic derivatives and gives an explicit potential and a ground-state certificate in one theorem. The static results would live under `DFT/Continuum/Torus/GroundState`. The many-particle milestones below use different hypotheses from time-dependent density reconstruction.

1. **D8a · One particle, smooth positive density.** Take periodic `ρ ∈ C²`, `ρ > 0` and `∫ρ = 1`. In the project convention `H = −Δ + v`, set `u = √ρ` and `v = Δu/u`. Prove the ground-state identity `⟨f,Hf⟩ = ∫ u² |∇(f/u)|²` for smooth periodic f, extend to the form domain, and identify equality with scalar multiples of u. This gives the minimizing density, energy zero in this gauge and uniqueness of the scalar potential up to an additive constant. The same calculation suggests a later extension to higher-dimensional tori. [Interval Picone proof](../DFT/Continuum/Line/GroundState/Box/Picone.lean) · [Periodic weak derivatives](../ForMathlib/Analysis/Fourier/TorusDeriv.lean)
2. **D8b · Many-particle ensemble representability.** For Sutter et al.’s spin-½ fermions on the one-dimensional torus, target `ρ ∈ H¹` bounded away from zero with `∫ρ = N`. Under the paper’s interaction form bound, construct a representing scalar potential in `H⁻¹/ℝ` and a ground-state ensemble. First formalize the distributional pairing with the density and the form bound. Reuse the general Lieb variational inequalities where their hypotheses apply. The current continuum setting uses real wavefunctions and multiplication potentials, so the ensemble and distributional pairing need an explicit bridge. [Sutter et al.](https://arxiv.org/abs/2312.07225) · [General Lieb functional](../DFT/Continuum/General/Lieb.lean)
3. **D8c · Noninteracting Kohn–Sham uniqueness.** For Corso’s periodic noninteracting Hamiltonian with distributional scalar potentials, prove positivity of ground-state densities and uniqueness of the potential modulo constants. Match the spinless sector and the circumference and kinetic conventions before specializing the D8b existence argument to zero interaction. Combine existence and uniqueness to characterize representable densities and recover the derivative of the noninteracting Lieb functional along fixed-mass variations. Interacting uniqueness for the same rough potentials is a separate question. [Corso](https://arxiv.org/abs/2501.13513) · [Neumann interval counterpart](../DFT/Continuum/Line/GroundState/KohnSham/Neumann/Exact.lean)

**D9 · Positive temperature.** Begin with the free-ring heat trace at β > 0. For the canonical N-particle problem, the next steps are trace-class control for the interacting Gibbs operator, the thermal variational principle and uniqueness of the scalar potential modulo constants. Sutter et al. give the target density class and differentiability result. B4 supplies the finite-dimensional benchmark. [Thermal ring theorem](https://arxiv.org/abs/2508.07784) · [Finite Gibbs variational principle](../QM/Finite/GibbsVariational.lean)

**D10 · A periodic benchmark in two and three dimensions.** For spinless noninteracting fermions on the unit torus with volume one and zero scalar potential, fill all plane waves through a complete kinetic shell. Prove that the Slater determinant minimizes energy, that its energy is the sum of the occupied `4π²|k|²`, and that its density is the constant N. Treat open-shell degeneracy separately. The existing spectral construction supplies ingredients for extensions to nonzero interaction. [Periodic spectral resolution](../DFT/Continuum/Torus/TimeDependent/Density/Spectral/Pilot.lean) · [Free fermions on the interval](../DFT/Continuum/Line/GroundState/Free/Fermions.lean)

<a id="plan-superconductivity"></a>

### 6.10 Proposed superconductivity milestones

**Pairing and electromagnetic fields**

- **G1 · Nambu–Gor’kov and Bogoliubov–de Gennes (BdG).** With spinor `(c, c†)`, derive the CAR constraints on the generalized one-body density matrix, including antisymmetry of the anomalous block and `0 ≤ Γ ≤ 1`. For one spinful orbital with a pairing source, compare the exact Fock-space Green function with the BdG resolvent. Setting the source to zero recovers the normal propagator. In a number-conserving equilibrium state, the anomalous expectation vanishes by U(1) symmetry. [Finite CAR operators](../QM/ManyBody/Fock.lean) · [Real-time Green functions](../QM/Green/RealTime.lean) · [Nambu](https://doi.org/10.1103/PhysRev.117.648)
- **G2 · Yang’s pair ODLRO.** Use the unnormalized two-particle density matrix restricted to antisymmetric pairs. For m on-site pairs on L sites in a normalized η-pair state, target the occupation `m(L−m+1)/L` of the normalized staggered pair mode. When `m/L → ν ∈ (0,1)`, this gives a macroscopic eigenvalue even with fixed particle number and a vanishing anomalous expectation. Record the pair-space normalization so B2 and G1 use compatible conventions. [Two-particle density matrix](../QM/ManyBody/RDM2.lean) · [Yang’s criterion](https://doi.org/10.1103/RevModPhys.34.694) · [η-pairing construction](https://doi.org/10.1103/PhysRevLett.63.2144)
- **G3 · Minimal coupling.** Fix charge, orientation and units. On a lattice, show that adding a site-phase difference to the link phases gives unitary conjugation of the Hamiltonian and leaves the loop flux invariant modulo a flux quantum. On a torus, target the corresponding quadratic-form identity for `−i∇ − qA`. Reuse D7’s gauge-action lemmas and F5’s one-particle flux spectrum. [Gauge action on kinetic energy](../QM/ManyBody/Torus/RingGaugeKinetic.lean)
- **G4 · Electronic and nuclear time scales.** Start with a prescribed slow nuclear trajectory and a smooth electronic band separated by a uniform gap. Specialize A2’s `O(ε)` leakage estimate. The Born–Oppenheimer extension introduces nuclear kinetic energy, an effective nuclear Hamiltonian with Berry connection, and a dynamical error bound in a specified mass-ratio limit. [Existing adiabatic theorem](../QM/Finite/Adiabatic.lean) · [Spohn and Teufel](https://arxiv.org/abs/math-ph/0104024)

**Electron–phonon and correlation effects**

- **G5 · Migdal.** Start with a finite electron–phonon model, oscillator cutoff and explicit one-loop vertex expression. The metallic target is suppression of the vertex correction relative to the bare vertex as the phonon-to-Fermi energy ratio tends to zero. State the dispersion, coupling scaling, external momenta and frequencies, and the domain of uniformity. Removing the momentum and phonon cutoffs is part of the estimate. [Migdal](https://jetp.ras.ru/cgi-bin/e/index/e/7/6/p996?a=list)
- **G6 · Eliashberg.** Use C4 and G1 to express the normal mass renormalization and anomalous self-energy on a finite Matsubara grid for a specified phonon kernel. Prove that the normal branch solves the gap equation and that its linearization admits a nonzero solution exactly when the pairing operator has eigenvalue one. Control of frequency truncation, bifurcation of the nonlinear solutions and the physical accuracy of the vertex approximation are later milestones. [Eliashberg](https://www.jetp.ras.ru/cgi-bin/e/index/e/11/3/p696?a=list)
- **G7 · Mermin–Wagner.** For a finite-range isotropic Heisenberg ferromagnet at positive temperature, derive a finite-volume bound on magnetization in a symmetry-breaking field. Use the divergent infrared sum in dimensions one and two, taking the thermodynamic limit before sending the field to zero. The target is absence of spontaneous magnetization. A superconducting U(1) version needs its own order parameter and interaction hypotheses; algebraic correlations in two dimensions are compatible with vanishing spontaneous order. [Finite Gibbs theory](../QM/Finite/Gibbs.lean) · [Mermin and Wagner](https://doi.org/10.1103/PhysRevLett.17.1133) · [Hohenberg](https://doi.org/10.1103/PhysRev.158.383)
- **G8 · Kohn–Luttinger.** Fix a three-dimensional Fermi surface and a short-range repulsion. Compute the second-order particle–hole contribution to the Cooper kernel and certify a negative partial-wave coefficient for an explicit interaction and channel in the stated sign convention. A claim about the full many-body instability or transition temperature also needs control of higher orders. This gives a pairing route independent of the phonon model in G5. [Kohn and Luttinger](https://doi.org/10.1103/PhysRevLett.15.524)

## Milestone log

<details>
<summary>Milestones from 25 November through 3 December 2026</summary>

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
- 2026-12-01: density-regularity step D1 done (approved by Miguel): `ρ` is differentiable off the nuclei (`steiner_density`). Positivity of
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
- 2026-12-03: C7 thermal inverse stability proved for finite Lehmann spectra at fixed interaction, temperature and chemical potential.
- 2026-12-03: C4 complete. Proved the eight specified Matsubara results, including the symmetric fermionic sum and the positive-frequency retarded identity.
- 2026-12-03: C7 thermal round-trip criterion proved for normalized finite spectral data.
- 2026-12-03: Proved both directions of the Borland–Dennis occupation characterization, with a four-determinant realization and independent proofs of the pair equalities and inequality.
- 2026-12-03: B5 complete. Proved single occupancy of complementary pairs, exact pinning and the quasipinning bound in strictly ordered natural orbitals.
- 2026-12-03: Completed A4++ stage E with the normalized spherical harmonic addition theorem.
- 2026-12-03: Completed A7 tier 3 and track A with Courant’s bound for weak Dirichlet eigenfunctions on the interval.
- 2026-12-04: Completed F3 with both ground-space criteria and the triangle, four-site and cuboctahedron examples.

</details>
