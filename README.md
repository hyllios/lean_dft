# lean_dft — density-functional theory formalized in Lean 4: quantum mechanics, lattices, and continuum systems

A Lean 4 / Mathlib formalization of the foundations of density-functional theory (DFT) and of the quantum
mechanics it rests on.

## Repository map

| Looking for | Start here |
|---|---|
| Hohenberg–Kohn on a lattice | [Generic HK theorem](DFT/Lattice/GenericHK/Main.lean) · [Codimension of exceptional densities](DFT/Lattice/GenericHK/Codimension.lean) |
| Ground-state DFT on the line | [Hohenberg–Kohn with Neumann walls](DFT/Continuum/Line/GroundState/HK/Neumann.lean) · [Exact Kohn–Sham scheme with Neumann walls](DFT/Continuum/Line/GroundState/KohnSham/Neumann/Exact.lean) |
| Scope framework for finite-dimensional functional theories | [States, densities and potentials](DFT/Scope/Basic.lean) · [Hohenberg–Kohn theorem](DFT/Scope/HK.lean) |
| Time-dependent DFT | [Lattice](DFT/Lattice/TDDFT/) · [Position-space inverse theorem on the torus](DFT/Continuum/Torus/TimeDependent/Density/SpectralLimit/Representability.lean) · [Prescribed current on a ring](DFT/Continuum/Torus/TimeDependent/Current/Ring/Representability.lean) |
| Green's functions | [Lehmann representation](QM/Green/Lehmann.lean) · [Representability](QM/Green/Representability.lean) |
| Schrödinger operators | [Molecular Hamiltonian](QM/Schrodinger/Molecular.lean) · [HVZ, Zhislin and molecular ground states](QM/Schrodinger/HVZ/Ground.lean) |

<details>
<summary>Folder tree (two levels)</summary>

```text
DFT/                    Density-functional theory
├── Continuum/          General configuration spaces, the line, the torus and Coulomb systems
├── Lattice/            Lattice HK, Kohn–Sham, time-dependent DFT and RDMFT
└── Scope/              Finite-dimensional functional theories
QM/                     Quantum mechanics
├── AngularMomentum/    Angular momentum coupling and spherical harmonics
├── Finite/             States, dynamics and equilibrium in finite dimensions
├── Green/              Green's functions, self-energies and representability
├── ManyBody/           Fock space, reduced density matrices and Hartree–Fock
├── Schrodinger/        Continuum Schrödinger operators and molecular spectra
└── Spin/               Spin algebra and coupling
ForMathlib/             Mathematics used by the physics libraries
├── Algebra/            Polynomials and ordered algebra
├── Analysis/           Convex analysis, differential operators and special functions
├── Basic/              Real sign identities
├── GroupTheory/        Permutations of pairs
├── LinearAlgebra/      Matrices, quadratic forms and spectral theory
├── MeasureTheory/      Integration and Hausdorff dimension
├── Order/              Finite sublevel sets
└── Topology/           Topological and variational lemmas
blueprint/
└── src/                LaTeX chapters and theorem dependencies
docs/
└── proposals/          Development plans
home_page/              Project website source
numerics/
├── f3/                 Pure-state v-representability on small lattices
├── green/              Green's-function calculations
└── lattice_hk/         Lattice Hohenberg–Kohn calculations
scripts/
├── ci/                 Repository checks
└── gen/                Lean certificate generators
tests/
└── acceptance/         Acceptance statements and project checks
memory/
├── docs/               Notes on specification changes
└── tests/              Notes on acceptance checks
.github/
└── workflows/          Build and publication workflows
```

</details>

The [module index](docs/MODULES.md) lists every Lean file. The [architecture guide](docs/ARCHITECTURE.md)
explains the import order within and between libraries.

## Overview

The blueprint is organized in three parts.

1. **Quantum mechanics and many-body theory** (`QM`): finite-dimensional quantum mechanics (ground states, time
   evolution, the adiabatic theorem, the Schmidt decomposition), angular momentum and its coupling (Clebsch–Gordan
   coefficients, 3j/6j/9j symbols, Biedenharn–Elliott), fermions with finitely many modes (Fock space, Slater states and
   Wick's theorem, reduced density matrices, Hartree–Fock theory), and Green's functions (Lehmann representation).
2. **DFT on lattices** (`DFT/Lattice`, `DFT/Scope`): Hohenberg–Kohn (HK) and its failures, a **generic HK theorem**
   (spinless and spin-resolved, with non-uniquely v-representable densities of codimension ≥ 2), Kohn–Sham theory
   (existence and generic uniqueness of the potentials, convergence of the regularised iteration), time-dependent DFT,
   reduced-density-matrix functional theory (RDMFT), and a unified framework for finite-dimensional functional
   theories (`DFT/Scope`) of which lattice DFT and RDMFT are instances.
3. **DFT in the continuum** (`DFT/Continuum`): HK on a general configuration space, conditional on unique continuation;
   unconditionally for one particle in a box and for `N` interacting bosons or fermions on a line (`H¹₀` states,
   continuous potentials, unique continuation proved); N-representability; v-representability (dense, but meagre);
   Kohn–Sham theory; measure potentials; Neumann walls with `H⁻¹` potentials, where every positive `H¹` density is
   v-representable and the exact Kohn–Sham scheme holds (after Corso); time-dependent v-representability on the torus.

All project-owned declarations—including `private`, `module`-private, and internal kernel constants—use only
the standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and there is no `sorry`.

**Website:** <https://hyllios.github.io/lean_dft/>. It has the blueprint, a human-readable account of every
definition and theorem with links to the Lean code ([web](https://hyllios.github.io/lean_dft/blueprint/),
[pdf](https://hyllios.github.io/lean_dft/blueprint.pdf),
[dependency graph](https://hyllios.github.io/lean_dft/blueprint/dep_graph_document.html)).

- [`docs/MAIN_RESULTS.md`](docs/MAIN_RESULTS.md): the list of main results (checked in CI to exist and to be in the blueprint).
- [`docs/SURPRISES.md`](docs/SURPRISES.md): published claims the formalization refuted, hypotheses that turned out
  unnecessary or necessary, statements that were false as first drafted.

## Main results

### Part I: quantum mechanics and many-body theory

Selected results (see the blueprint chapters on finite-dimensional quantum mechanics, angular momentum, many-body
theory and Green's functions):

* `adiabatic` (`QM/Finite/Adiabatic`): the adiabatic theorem for a gapped eigenvalue, `‖(1 − P(1)) U_ε(1) P(0)‖ ≤ C ε`.
* `biedenharn_elliott` (`QM/AngularMomentum`): the Biedenharn–Elliott identity, on top of Clebsch–Gordan coefficients
  and the 3j, 6j and 9j symbols.
* `wick_of_proj`, `wick_quasiFree` (`QM/ManyBody/QuasiFree{,Mixed}`): Wick's theorem for Slater and mixed quasi-free
  states (for every Hermitian `γ`, see `docs/SURPRISES.md`).
* `lieb_variational`, `exists_hf_minimizer`, `hf_aufbau` (`QM/ManyBody/HartreeFock{,Aufbau}`): Lieb's variational
  principle, existence of Hartree–Fock minimisers, and no unfilled shells.
* `matsubaraGreen_sub_beta`, `tendsto_sum_matsubaraTransform`, `matsubaraTransform_eq_greenState`
  (`QM/Finite/Matsubara`, `QM/Green/Matsubara`): finite-dimensional Matsubara formalism (KMS (anti)periodicity,
  Lehmann representation, fermionic Matsubara sums, and continuation `G^M(iω_n) = G^R(μ + iω_n)`).
* `hubbard_attractive_unique`, `phDn_hubbardHamPH` (`QM/ManyBody/Lattice/{Hubbard,LiebAttractive,HubbardParticleHole}`):
  Lieb's attractive Hubbard theorem (unique `S = 0` ground state with positive definite coefficient matrix via
  spin-space reflection positivity on any connected graph) and the bipartite partial particle–hole map
  `Φ_A H_PH(t, U) Φ_A† = H_PH(t, -U)`.

### Part II: DFT on lattices

#### Generic Hohenberg–Kohn theorem

```lean
theorem DFT.Lattice.GenericHK.generic_hk_lattice_fermions
    {G : SimpleGraph (Fin M)} [DecidableRel G.Adj] (hG : G.Connected)
    {t : ℝ} (ht : t ≠ 0) (hN0 : 0 < N) (hNM : N < M) (Vint : Conf M N → ℝ) :
    ∃ Z : Set (Fin M → ℝ), IsClosed Z ∧ interior Z = ∅ ∧ MeasureTheory.volume Z = 0 ∧
      {v | NonUV (H0F G t Vint) occF v} ⊆ Z
```

Take `N` spinless fermions on any connected lattice (graph) with `M` sites, hopping `t ≠ 0`, and any
density–density interaction. Call a potential `v` bad if some ground state of `H(v)` is also a ground state
of a potential that differs from `v` by more than a constant. The bad potentials lie in a closed, nowhere
dense set of Lebesgue measure zero. So the HK theorem holds for almost every potential, although it fails on
lattices in general (Penz & van Leeuwen, *J. Chem. Phys.* **155**, 244111 (2021)). Penz & van Leeuwen,
*Quantum* **7**, 918 (2023), left this potential-side statement open.

`generic_hk_lattice_fermions_w` extends the theorem to edge-dependent, symmetric hopping amplitudes `t a b`
that all have the same sign.

#### Non-uniquely v-representable densities have codimension ≥ 2

```lean
theorem DFT.Lattice.GenericHK.dimH_nonUVDens_lattice_fermions {G : SimpleGraph (Fin M)} [DecidableRel G.Adj]
    (hG : G.Connected) {t : ℝ} (ht : t ≠ 0) (hN0 : 0 < N) (hNM : N < M) (Vint : Conf M N → ℝ) :
    dimH (NonUVDens (H0F G t Vint) occF) ≤ (M : ENNReal) - 3
```

`NonUVDens` is the set of densities of normalised, non-degenerate ground states of `H(v)` that are also
ground states of some `H(v')` with `v - v'` not constant. Under the hypotheses of the generic HK theorem
this set has Hausdorff dimension at most `M - 3`. Densities lie in the `(M-1)`-dimensional hyperplane
`Σ ρ_i = N`, so the non-uv densities have codimension at least 2 there. This sharpens the measure-zero
result of Penz & van Leeuwen (2021, Theorem 11). The bound is sharp: on the two-fermion square the non-uv
densities contain a segment (their Eq. (52)). `dimH_nonUVDens_lattice_fermions_w` covers common-sign,
edge-dependent hopping; `dimH_nonUVDens_le` is the abstract version (any symmetric `H0`, fixed particle
number, and a nonzero polynomial vanishing on the non-uv potentials). Proof: a gapped ground state keeps its
density when the potential moves along its invisible directions (a subspace of dimension ≥ 2), so locally
every non-uv potential can be moved to a slice of dimension ≤ `M - 2` on which the Krylov polynomial does
not vanish identically; its zero set there has Hausdorff dimension ≤ `M - 3` (`dimH_zeroSet_add_one_le`),
and the density is Lipschitz in the potential near a gapped ground state
(`dimH_image_le_of_pointwise_lipschitz`).

#### Spin-resolved generic Hohenberg–Kohn theorem

`generic_hk_spin`: for `N↑` spin-up and `N↓` spin-down electrons (`0 < Nσ < M`) on a connected lattice,
with spin-conserving hopping of a common sign and any diagonal interaction (e.g. Hubbard,
`generic_hk_hubbard`), the spin-dependent potentials `(v↑, v↓)` at which some ground state is shared with
a potential differing by more than a separate constant on each spin form a closed, nowhere dense,
Lebesgue-null set. The separate constants are the known non-uniqueness of spin-DFT (a uniform magnetic
field along the quantisation axis); generically there is no other. The proof shows that the
strong-potential leading coefficient of the two species factorises into the spinless ones.
In spin-DFT language (`generic_hk_spin_field`, with `v↑ = v - B`, `v↓ = v + B`): a uniform shift of the
magnetic field `B` never changes the ground state (`groundState_field_shift`), and for almost every
`(v, B)` it is the only freedom besides the usual constant in `v`.

#### Kohn–Sham theory

| Theorem | Statement |
|---|---|
| `ks_potential_exists_interior` | every density with `0 < ρ_i < 1` and `Σ ρ_i = N` is the ground-state (ensemble) density of a non-interacting system in some potential |
| `ks_potential_generic_unique` | for almost every potential, the non-interacting ground state determines the Kohn–Sham potential up to a constant (the generic HK theorem with no interaction); `_w`: edge-dependent hopping |
| `aufbau_lowest` | a set of orbitals minimises the non-interacting energy exactly when it consists of the lowest orbitals |
| `lattice_myksoda` | the regularised KS iteration (MYKSODA; Penz, Laestadius, Tellgren, Ruggenthaler, *PRL* **123**, 037401 (2019)): energies decrease, limit points exist and are regularised ground states, and the KS potentials converge along subsequences |

`lattice_myksoda` is the corrected statement from the paper's erratum. The original paper's convergence
proof is wrong.

#### Time-dependent DFT

Lattice TDDFT reduces to ODEs (Farzanehpour & Tokatly, *Phys. Rev. B* **86**, 125130 (2012)): the
force-balance equation `K(ψ) v = q(ψ) - n̈` lets one eliminate the potential, which gives a nonlinear
Schrödinger equation.

* `td_existence`, `td_uniqueness` (their Theorem 1): from an initial state in
  `Ω = {det(K + 𝟙𝟙ᵀ) ≠ 0}` that reproduces `n(t₀)` and `ṅ(t₀)`, every density with continuous `n̈` is
  produced, locally in time, by a potential that is unique up to a constant (Picard–Lindelöf). In
  Lean the constant is fixed by the gauge `Σᵢ vᵢ(t) = 0`: uniqueness is among potentials obeying it
  (removing the gauge needs the time-dependent phase transformation of `ψ`, not formalised).
* Their Theorem 2 claims every ground state on a connected lattice is in `Ω`, so that every
  consistent density is produced by a potential. It does not hold in general
  (`TDDFT/Counterexample`). The ground state `ψ₀ = (0, 2, 1, 4, 2, 0)` of two fermions on the
  square at `v₀ = (3/4, -3/4, -3/4, 3/4)` is shared with another potential, so `K(ψ₀, 0)` has the
  non-constant zero mode `w = (1, 1, -1, -1)` (`square_kMat_degenerate`, `kfb_sq_w`). Hence
  `(ψ₀, 0) ∉ Ω` (`square_not_mem_omega`), and `ft_theorem2_counterexample` gives a consistent
  density `n(t) = ρ₀ + (t − t₀)²/2 · (q − w)` (right initial density and current, `Σ n̈ = 0`,
  smooth) that no potential produces from `ψ₀`: force balance at `t₀` would give
  `w·(q − w) = w·q`, i.e. `|w|² = 0`.
* `generic_ground_mem_omega`: the corrected statement. For almost every static potential, every (real)
  ground state of lattice fermions is in `Ω`, so TDDFT starting from it is well posed.
* `td_global` (continuation in time): the norm is conserved, so the only way the TDDFT solution can
  stop is by reaching the boundary of `Ω`. For every `T`, either the potential exists on all of
  `[t₀, T]`, or the evolution comes arbitrarily close to `det(K + 𝟙𝟙ᵀ) = 0` before `T`. Solutions
  of the reduced (potential-eliminated) Schrödinger equation that stay in `Ω` are unique on the
  whole interval (`goodOn_unique`); uniqueness among arbitrary potentials is proved only locally
  (`td_uniqueness`).
* Spin-resolved TDDFT (`TDDFT/Spin`): with two conserved particle numbers the force-balance matrix
  of `(n↑, n↓)` always has two zero modes, so the theory is run on `2M - 1` reduced observables with a
  single conserved sum, and all spinless results apply. `generic_ground_mem_omega_spin`: for almost
  every spin-dependent potential every ground state lies in `Ω` (via the spin-resolved (H\*) and the
  invariance of Krylov determinants under constant energy shifts). `td_spin_existence`,
  `td_spin_uniqueness`: the spin densities `(ρ↑, ρ↓)(t)` determine `(v↑, v↓)(t)` up to one constant
  per spin (in Lean, among gauge-fixed potentials, as for `td_uniqueness`).
* Frozen densities (`TDDFT/Frozen`): an eigenstate of `H0` whose configurations all have the same
  occupations is an eigenstate for every potential, so its density never moves, whatever `v(t)` is,
  and the potential is completely undetermined. `not_mem_omega_of_frozen` derives `ψ ∉ Ω` from
  `td_uniqueness`. For the half-filled Hubbard dimer the `S_z = 0` triplet is such a state for every
  `t` and `U` (`hubbard_triplet_frozen`, `hubbard_triplet_not_mem_omega`): total-density TDDFT for
  spinful electrons fails for it outright.
* Dimer reality check (`TDDFT/Dimer`): for one particle on two sites the general machinery gives
  `K = 2Tb [[1,-1],[-1,1]]` with `b = Re(ψ̄₀ψ₁)`, so `Ω = {b ≠ 0}`; the speed limit
  `ṅ₀² ≤ 4T² n₀n₁` holds with equality exactly outside `Ω`; the potential is
  `(v₀ - v₁)² (4T² n₀n₁ - ṅ₀²) = (n̈₀ + 2T²(n₀ - n₁))²`, the known closed form; every eigenstate lies in
  `Ω`, while the Rabi oscillation of a particle released from one site never does.
* `van_leeuwen` (van Leeuwen's theorem on the lattice): the density of any trajectory of any system,
  driven by a continuous potential, is reproduced locally in time by any other system on the same
  sites, starting from a state in its own `Ω` with the same initial density and current. The
  potential of the second system is unique (`van_leeuwen_unique`).
* `td_kohn_sham`: time-dependent Kohn–Sham. Start the interacting system from any real state
  (e.g. its ground state). If the initial density is that of a pure non-interacting ground state of
  `H_s(v_s)`, with `v_s` outside a closed, nowhere dense, null set, then a unique time-dependent
  Kohn–Sham potential reproduces the interacting density near `t₀`.
* `td_kohn_sham_ensemble`: the same without the pure-state assumption. Any ground-state ensemble
  `Γ` of `H_s(v_s)` (as produced by `ks_potential_exists`) works: `Γ = Σ_k b_k b_kᵀ` (`ens_purify`),
  and the ensemble members evolve under one common Kohn–Sham potential, unique for that
  decomposition `b` (independence from the choice of decomposition is not stated). The proof
  purifies the ensemble into one state on configurations `C × κ` and reuses van Leeuwen's theorem
  (`van_leeuwen_ens`).

#### Reduced-density-matrix functional theory (`DFT/Lattice/RDMFT`)

* `coleman`: Coleman's theorem, the ensemble N-representability of the one-body density matrix.
* `rdmDetermines_of_trivialStab`, `not_rdmDetermines_of_stab`: the one-body stabilizer of the ground state decides
  whether the one-body density matrix determines the one-body Hamiltonian (HK for RDMFT).
* `not_rdmDetermines_of_card`: if `C(M, N) + 1 ≤ C(M + 1, 2)`, the one-body density matrix of a gapped ground state
  never determines `h`, for every interaction (dimension counting).
* `not_ks_of_not_idem`: there is no Kohn–Sham system for a non-idempotent one-body density matrix;
  `generic_nonidem_W42` gives an unconditional instance (two fermions on four sites with pair hopping).
* `rdmftScope_Be`: in the unified framework below, the ensemble range of RDMFT is the set of one-body matrices with
  `0 ≤ γ ≤ 1` and trace `N`.

#### A unified framework for finite-dimensional functional theories (`DFT/Scope`)

After Wang, Liebert, Penz and Schilling: a Hermitian `H₀` and observables `B_i` on `𝕜^d`, densities `ρ_i = ⟨B_i⟩`,
the pure and ensemble ranges `B_p`, `B_e` and the functionals `F_p`, `F_e`.

* `Be_eq_convexHull_Bp`, `Bp_eq_Be_of_abelian`: `B_e` is the convex hull of `B_p`; they agree for commuting observables.
* `Fe_eq_iSup`: Lieb duality on `B_e`; `lieb_eq_Fe`: lattice DFT is an instance (`latticeScope`), and Lieb's
  functional is its `F_e`.
* `isCritical_iff_det`, `strong_hk`: critical states via a real Gram determinant, and the strong HK theorem.
* `ensemble_vrep`, `eigenstate_vrep`: ensemble v-representability in the intrinsic interior of `B_e`, and
  representability of regular values by eigenstates.
* `reduce_Fp`, `purify_Fp`, `qq_Fe_lt_Fp`: reduction and purification of a scope; for the double qubit `F_e < F_p`
  at a point.

### Part III: DFT in the continuum

#### General configuration spaces and the box

* `hk_of_ucp` (`Continuum/General/HK`): HK for a configuration space `(X, μ)` (e.g. `ℝ^{3N}`), with the kinetic
  energy and interaction as a bilinear form on a form domain and one-body potentials coupled by `Σᵢ w(xᵢ)`: same
  density ⇒ potentials differ by a constant, assuming separation (fundamental lemma), rigidity of the coupling, and
  unique continuation of the ground state. `lattice_hk_of_hstar` recovers the lattice theorem: there, unique
  continuation is "no zero amplitude", supplied by (H\*).
* The Lieb functional (`Continuum/General/Lieb`): `F(ρ) = sup_v (E(v) − ρ(v))` lies below the constrained search,
  gives back `E(v) = inf_ψ (F(ρ_ψ) + ρ_ψ(v))`, is convex, and has `-v` as a subgradient at a ground-state density of
  `v`; HK says this subgradient is unique up to constants (`subgrad_unique`).
* One particle on `[0, 1]` with hard walls and a continuous potential (`Continuum/Line/GroundState/Box`): ground states exist
  (`exists_isGS`, by shooting and the Picone inequality), their zeros cannot accumulate, and `hk_box_complete` is HK
  with no assumption at all; `lieb_box` is the Lieb functional in the box.

#### `N` particles on a line (`Continuum/Line`, Dirichlet walls)

States are `H¹₀` functions on the cube `[0, 1]^N` (bosons, fermions, or mixed exchange symmetry), with continuous
external potential `v` and continuous symmetric interaction `w`.

* Ground states exist (`exists_isGS_W_cont`); for free fermions they are Slater determinants (`slater_isGS`).
* Unique continuation for bosonic and fermionic ground states (`ucpW_bos`, `ucpW_fer`), hence
  **HK for interacting particles on a line** (`hk_line_W_cont_stat`) and the Lieb functional with a unique
  subgradient (`lieb_line_W_cont`); the same in every spin sector (`hk_line_WY`), spin-DFT (`hk_SD`, `sdft_hk_mixed`),
  the Lieb–Mattis theorem (`lieb_mattis_W`), the Tonks–Girardeau gas (`tonks_girardeau_W`) and the Girardeau image
  characterised by pairwise collision traces (`CollisionTrace.collisionTrace_iff`).
* N-representability: every density with `√ρ ∈ H¹₀` is N-representable (`nrepW_of_sqrt`), and Lieb's
  characterisation holds (`lieb_characterisation`).
* v-representability: v-representable and Kohn–Sham densities are dense (`dense_pureVRepW`, `ks_dense`), and so are
  the non-v-representable ones (`vrep_nonvrep_dense`); but interacting ground-state densities have a `C¹` profile, so
  v-representable densities are meagre (`vrep_meagre`, `fer_vrep_meagre`, `ks_meagre`). A kinked density is
  N-representable but not v-representable for any `N` (`kink_nrep_not_vrep`). Ground-state density profiles are
  positive on `(0, 1)` (`gs_profile_pos`).
* Kohn–Sham theory on `H¹₀` (`Line/GroundState/KohnSham/Dirichlet/Basic`): the Hxc potential is unique up to a constant (`ks_unique`),
  and `E = T_s(ρ) + ∫ v ρ + E_Hxc(ρ)` (`ks_decomposition`).

#### Measure potentials (`Line/GroundState/MeasurePotential`)

Potentials that are finite measures on `[0, 1]` (e.g. δ-functions):

* One particle: `hk_meas` (HK up to `C dx + a δ₀ + b δ₁`), and the measure-v-representable densities explicitly
  (`vrepMeas_iff_explicit`).
* Interacting particles: `hk_meas_N`, the same HK statement for `N` bosons or fermions; ground-state densities are
  Hölder continuous of order `5/8` (`rhoHat_holder`), so measure-v-representable densities are still meagre
  (`vrepMeas_meagre`, `vrepMeasN_meagre`).

#### Neumann walls and `H⁻¹` potentials (`Line/GroundState/Neumann`, `Line/GroundState/KohnSham/Neumann`, after Corso)

* `vrepNH_iff` (Corso's Theorem 2.3): for bosons or fermions and any continuous interaction, `ρ ∈ H¹(0, 1)` is a
  ground-state density of some `H⁻¹` potential iff `ρ > 0` on `[0, 1]` and `∫ ρ = N`.
* `hkNH` (Corso's Theorem 2.9): HK with Neumann walls and `H⁻¹` potentials.
* The exact Kohn–Sham scheme: the Lieb functional is differentiable (`hasDerivAt_liebNH`, Corso's Lemma 6.1),
  `ks_exact` gives a unique Kohn–Sham potential with `v_s = v + v_H + v_xc` (`hasDerivAt_xcNH`), `T_KS` is attained by
  the lowest orbitals (`tksNH_attained`, Lemma 6.2), and `ks_aufbau` is the Aufbau principle (Theorem 2.15). For
  bosons the non-interacting functional is von Weizsäcker's (`liebNH_bos_free`).

## Structure

Three Lean libraries, strictly layered (`ForMathlib ← QM ← DFT`, enforced in CI by `scripts/ci/check_layers.py`):

| Library | Content |
|---|---|
| `ForMathlib` | pure mathematics (imports only `ForMathlib` and `Mathlib`), candidates for Mathlib: convex analysis (Ekeland, Brøndsted–Rockafellar, Moreau–Yosida), Sturm–Liouville theory and Green operators on `[0, 1]`, eigenbases of compact operators and semibounded forms, weak derivatives and traces on the cube, measures on the unit cube, the direct method, zero sets of polynomials and their Hausdorff dimension, Cauchy–Binet |
| `QM` | generic quantum mechanics and many-body theory, candidates for Physlib (`Finite`, `AngularMomentum`, `Spin`, `ManyBody`, `Green`); basic QM is imported from [Physlib](https://github.com/leanprover-community/physlib) |
| `DFT` | density-functional theory: `DFT/Lattice/` (finite lattices, namespace `DFT`), `DFT/Scope/` (the unified framework, namespace `DFT.Scope`) and `DFT/Continuum/` (general configuration spaces, the box, `N` particles on a line; namespace `DFT.Continuum`) |

- [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md): the libraries, the order of the folders inside each library, and where new material goes.
- [`docs/MODULES.md`](docs/MODULES.md): every module with its content and size (generated from the module docstrings by `scripts/ci/gen_module_index.py`).
- [`docs/AGENTS.md`](docs/AGENTS.md): rules and checks for contributions (written with AI agents in mind; they apply to everyone).

## Further material

* `blueprint/`: LaTeX source of the blueprint (three parts: quantum mechanics, lattices, continuum). CI builds it into
  the website above. To build it locally, run `pip install leanblueprint`, then `leanblueprint web` or `leanblueprint pdf`.
* `docs/MAIN_RESULTS.md`: the main results; `docs/SURPRISES.md`: what the formalization found that was not expected.
* `docs/generic-hk-paper-proof.md`: the informal proof of the generic HK theorem, with the literature context
  and an independent review.
* `docs/formalization-log.md`: how the formal proofs were assembled.
* `docs/ROADMAP.md`: where the project is going (quantum mechanics → many-body theory → Green's functions → DFT).
* `scripts/ci/` contains the repository checks. `scripts/gen/` contains the generators for Lean certificates.
* `numerics/green/`, `numerics/lattice_hk/`, and `numerics/f3/` contain the numerical experiments.
  Run the lattice HK scripts from `numerics/lattice_hk/` to write results to its `data/` folder.

## Building

```bash
lake exe cache get              # download the Mathlib cache
lake build ForMathlib QM DFT
scripts/ci/test_axiom_check.sh     # the axiom audit must flag the exact planted public/private violations
scripts/ci/check_axioms.sh         # all project-owned decls (incl. private) use only standard axioms
python3 scripts/ci/check_hygiene.py --strict  # forbids sorry, bare/modified axiom decls, unsafe, duplicates, ...
scripts/ci/check_generated.sh      # generated Lean files are reproducible from their generators
python3 scripts/ci/check_layers.py   # library order, external-dependency allowlists, and folder DAG
python3 scripts/ci/gen_module_index.py --check
python3 scripts/ci/check_main_results.py --strict --list main_results.txt && lake exe checkdecls main_results.txt
lake exe checkdecls blueprint/lean_decls  # lean_decls is written by `leanblueprint web`
```

CI also checks that `ForMathlib.lean`, `QM.lean` and `DFT.lean` import every module (`mk_all-check`): after adding
a file, run `lake exe mk_all`. `scripts/ci/check_generated.sh` needs `sympy`.

Requires the Lean toolchain in `lean-toolchain` (currently `v4.36.0`). Mathlib is the one pinned by Physlib
(`lake-manifest.json`). On the shared host, budget four to eight cores across the build and run
the Lean checks in sequence. For example, one active compiler with `LEAN_NUM_THREADS=4` uses a
four-thread budget. Allow for each additional compiler when running jobs concurrently.

## Open directions

* Spinful (Hubbard) fermions: the spin-resolved theorem (spin-dependent potentials) is proved. For the
  total density with a spin-independent potential, `generic_hk_sym` reduces generic HK to a sector-wise
  Krylov condition (spin sectors), proved by exact certificates for the Hubbard dimer and triangle
  (`hubbard_dimer_generic_hk_ae`, `hubbard_triangle_generic_hk_ae`) and checked numerically up to 6
  sites; a proof for all lattices is open (the strong-potential limit is degenerate).
* Frustrated or complex hopping: (H\*), the generic HK theorem and the dimension bound need only nonzero
  hopping such that, for any two sites, all shortest paths between them have hopping products of one sign
  (`generic_hk_lattice_fermions_shortest`, `dimH_nonUVDens_lattice_fermions_shortest'`); this includes
  hopping that orbital sign changes bring to a common sign, and on bipartite graphs it is exactly that.
  Outside this class, the same three results hold on the square with one negative bond (π flux, `t₀₁ < 0`)
  for `0 < N < 4`, by exact leading-coefficient certificates (`hstar_frustrated_square`,
  `generic_hk_frustrated_square`, `dimH_nonUVDens_frustrated_square'`); with orbital sign changes, the
  generic HK theorem and the dimension bound then hold on the square for every nonzero hopping
  (`generic_hk_square_of_ne_zero`, `dimH_nonUVDens_square_of_ne_zero`). On the square, (H\*) itself is
  formalized only for the sign patterns above; on other graphs, the three results are open for hopping
  outside this class, and the other generic results are stated for hopping of a common sign. The library has real
  hopping only: complex hopping that no gauge makes real (Peierls phases of a magnetic flux other than 0 or
  π per loop) is not treated.
* Time-dependent DFT: local existence, global uniqueness, the blow-up alternative and spin-resolved
  densities are proved; how long a given solution actually stays in `Ω` is not controlled. TDDFT for
  the total density of spinful electrons (spin-independent potential) runs in the same framework, but
  whether its ground states generically lie in `Ω` is the time-dependent face of the open
  total-density problem above.

* Continuum: the unconditional static results described above are one-dimensional (`[0, 1]`, Dirichlet or Neumann walls). On a general
  configuration space (e.g. `ℝ^{3N}`) HK is proved only conditionally on unique continuation (`hk_of_ucp`).
  For time-dependent DFT on the periodic torus in dimensions up to three, Theorem 2.6 of
  arXiv:2611.22942 gives local existence and uniqueness of the mean-zero potential for admissible
  density trajectories (`DFT.Continuum.Torus.TimeDependent.Density.inverse_problem_position_weak_spectral`).

## License

Apache 2.0 (see `LICENSE`), the same license as Mathlib.

## Authors

Miguel A. L. Marques started the project with a Lean formalization of lattice density-functional theory, with assistance from Claude (Anthropic).

Stefano Pittalis contributes to selected parts of the project with assistance from Claude Opus 5.5 (Anthropic) and Codex (OpenAI).
