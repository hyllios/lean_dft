# Architecture of lean_dft

The repository holds three Lean libraries, strictly layered. The layering is checked in CI by
`scripts/ci/check_layers.py`: no import may go against the library order below, and inside a library no two folders may
import each other, directly or through a loop. Rules for contributors are in [`AGENTS.md`](AGENTS.md); plans in
[`ROADMAP.md`](ROADMAP.md); every module with a one-line summary in [`MODULES.md`](MODULES.md) (generated).

```
Mathlib  ←  Physlib (leanprover-community/physlib, pinned tag; brings Mathlib)
   ↑            ↑
ForMathlib  ←  QM  ←  DFT
```

| Library | Content | May import | Upstream target |
|---|---|---|---|
| `ForMathlib` | Pure mathematics with no physics. Paths mirror Mathlib areas. | `ForMathlib`, `Mathlib` | Mathlib |
| `QM` | Generic quantum mechanics and many-body theory, not specific to DFT. Basic QM (expectation values, variances, uncertainty, unbounded operators) comes from Physlib (`QM/Basic.lean`). | `ForMathlib`, `QM`, `Mathlib`, `Physlib`, `QuantumInfo` (shipped in the `Physlib` package) | Physlib (via PhyslibAlpha) |
| `DFT` | Density-functional theory: `DFT/Lattice`, `DFT/Scope`, `DFT/Continuum`. | all of the above (plus `DFT`) | — |

`PhyslibAlpha` (unreviewed) must not be imported, except the modules Miguel approved, listed in
`PHYSLIB_ALPHA_ALLOWED` in `scripts/ci/check_layers.py`; those exceptions apply only to `QM` and `DFT`
(never `ForMathlib`). `scripts/ci/check_layers.py` enforces the external-dependency allowlists (`ALLOWED_IMPORT_ROOTS`,
`PHYSLIB_ALPHA_ALLOWED`), the library order, and the folder DAG across both ordinary and module-system (`public`, `meta`,
`import all`) imports, including the library root files. The root files `ForMathlib.lean`, `QM.lean`, `DFT.lean` import every
module of their library; they are maintained with `lake exe mk_all` and checked in CI.

Code moved into `ForMathlib`/`QM` from `DFT` takes the namespace of the object it is about (Mathlib's where one
exists, e.g. `SturmLiouville`, `CompactEigenbasis`, `MeasureTheory.UnitCube`); call sites are updated in the same
commit, without deprecation aliases (`AGENTS.md` §5). Some earlier moves into `ForMathlib` still carry `DFT.…` names
(e.g. `ForMathlib/Analysis/Convex`); they are renamed when touched or upstreamed. File names do not repeat
their folder (`Neumann/Pot`, not `Neumann/NeuPot`). The torus modules moved into `ForMathlib`
(Fourier analysis and Sobolev spaces on the torus and the circle, and their scalar helpers) use the namespace
`ForMathlib`; those in `QM/ManyBody/Torus` use `QM.ManyBody.Torus`.

The blueprint (`blueprint/src/content.tex`) follows the same layering in three parts: quantum mechanics (`QM`),
lattices (`DFT/Lattice`, `DFT/Scope`), continuum (`DFT/Continuum`).

## `ForMathlib`

Folders follow Mathlib; there is no internal order beyond the import graph.

| Folder | Content |
|---|---|
| `Algebra/MvPolynomial`, `Algebra/Order` | harmonic polynomials, rational functions at generic points; quadratic inequalities |
| `Analysis/Calculus/Deriv` | derivatives from two-sided linear bounds (`hasDerivAt_of_sandwich`) |
| `Analysis/Convex` | Ekeland, Brøndsted–Rockafellar, Moreau–Yosida, dual attainment, the abstract MYKSODA iteration |
| `Analysis/InnerProductSpace` | eigenbases of compact symmetric operators and of semibounded forms with compact domain |
| `Analysis/Matrix` | joint eigenbases, real Gram determinants, rank-one spectral facts |
| `Analysis/ODE`, `Analysis/SturmLiouville` | linear ODEs; the Dirichlet problem, Green function and Green operator on `[0, 1]`, Sturm facts |
| `Analysis/Sobolev` | weak derivatives in the plane, traces of coordinate primitives on the cube, sections of ordering chambers |
| `Analysis/PoissonKernel` | the Poisson kernel is an approximate identity |
| `Analysis/Hardy` | Hardy's inequality `∫ ‖f‖²/‖x‖² ≤ (2/(d−2))² ∫ ‖∇f‖²` for Schwartz functions on `ℝ^d`, `d ≥ 3` |
| `Basic/Real/Sign` | `Real.sign` facts used for the weak derivative of `|f|` |
| `LinearAlgebra/Matrix` | Cauchy–Binet |
| `MeasureTheory/UnitCube` | `cubeVolume`, `productVolume` on `(0, 1)^d`; orthonormality and Parseval for product families |
| `MeasureTheory/ZeroSetDim` | Hausdorff dimension of zero sets of polynomials |
| `MeasureTheory/Function/L1Space` | limits of `L¹`-Cauchy sequences |
| `MeasureTheory/Integral/MeanInequalities` | Cauchy–Schwarz `integral_abs_mul_le_sqrt` |
| `Order/FiniteSublevel` | enumerating a function with finite sublevel sets |
| `Topology/Baire` | a closed set whose points are limits of its complement is nowhere dense |
| `Topology/Order` | the direct method of the calculus of variations (`exists_isMinOn_of_subseq`) |
| `Topology/Instances`, `Topology/Semicontinuity` | compactness of the unitary group; infima over fibres |

## `QM`: folder order

Each folder has the namespace `QM.<Folder>` (`QM.Finite`, `QM.ManyBody`, `QM.Green`, ...); a subfolder that holds a
theory of its own gets `QM.<Folder>.<Subfolder>` (`QM.ManyBody.Klyachko`, `QM.Schrodinger.HVZ`). Lemmas about objects
of Mathlib or Physlib keep the object's namespace (dot notation), e.g. `LinearPMap` or
`QuantumMechanics.SpaceDQuantumSystem`.

1. `QM/Basic.lean`: re-export of Physlib's basic quantum mechanics.
2. `AngularMomentum`: su(2) ladders, coupling, Clebsch–Gordan, 3j/6j/9j, Biedenharn–Elliott, orbital angular momentum.
3. `Spin` (imports `AngularMomentum`): the spin algebra of `N` spin-½ particles.
   `PauliMatrices` supplies the Cartesian observables used by finite qubit states, local Pauli action and DFT scopes.
4. `Finite` (imports `Basic`): finite-dimensional states and observables, ground states, evolution, the adiabatic theorem, Schmidt;
   Gibbs states, the KMS condition and the Gibbs variational principle for any Hermitian matrix (`Gibbs` → `KMS` →
   `GibbsVariational`).
   The `HeatTrace` namespace covers thermal fluctuations, weighted trace comparisons and bounds for
   diagonal measurements. `HeatFluctuation` leads to `HeatConvexity`. The other branch runs from
   `HeatWeights` through `HeatMixture` and `HeatPartition` to `HeatSampling`.
5. `ManyBody`: configurations, Fock space, Slater determinants, quasi-free states and Wick, RDMs, Hartree–Fock, spin-½ fermions.
   `ManyBody/Lattice/Order` treats the spin-half XXZ ferromagnet. The free-boundary comparison and
   the spin representation link the pinned bound to the thermal moment. `Grouped` sharpens the contour
   estimate, and `Blocks` uses localized spin deviations to determine the activation energy.
   `ManyBody/Localization` treats nearest-neighbour balls, Dirichlet trials and their Coulomb costs.
   `ManyBody/Klyachko`: Borland–Dennis and the generalized Pauli constraints. `ManyBody/Torus` (namespace
   `QM.ManyBody.Torus`): `N`-body states and operators on the torus in momentum space; `Position` (position-space
   densities, currents and solutions), `OneParticle` (the one-particle model) and `Ring` (gauge transformations and
   translations on the ring, namespace `QM.ManyBody.Torus.Ring`) build on it in that order.
6. `Green` (imports `ManyBody`): the Lehmann representation and the spectral function; retarded, advanced, greater,
   lesser and time-ordered functions of a density matrix (`RealTime`). `Green/TwoMode`: the two-mode (Hubbard atom) model, its
   representable sets and the branches of the self-energy functional (namespace `QM.Green`).
7. `Schrodinger` (namespace `QM.Schrodinger`): Schrödinger operators in the continuum, built on Physlib's
   `SpaceDQuantumSystem`: the kinetic energy is essentially self-adjoint with domain `H²` (`Kinetic`); Kato–Rellich
   (`KatoRellich`); the Coulomb bound and hydrogen-like atoms (`Coulomb`, `Hydrogen`); self-adjointness of
   molecular Hamiltonians (`Molecular`). Then three subfolders:
   - `Kato` (`QM.Schrodinger.Kato`): cusp conditions, the cut-off Jastrow gauge, Kato regularity and Kato's theorem,
     the one-electron density and Steiner's cusp.
   - `HVZ` (`QM.Schrodinger.HVZ`, imports `Kato`): the HVZ theorem, Zhislin's theorem and molecular ground states.
   - `Basis` (namespace `QM.Schrodinger.Basis`) covers Cartesian derivatives of radial orbitals,
     hydrogenic Fourier transforms and plane-wave cutoff errors. It uses the cusp and flux estimates.

   Declarations that take a system `Q : SpaceDQuantumSystem d` as an explicit argument (`Q.kineticSA`,
   `Q.kato_regularity`, ...) stay in Physlib's namespace `QuantumMechanics.SpaceDQuantumSystem`, so that dot notation
   works; they are declared with `_root_.QuantumMechanics.SpaceDQuantumSystem.` in their files. Likewise the abstract
   Kato–Rellich theorem lives in `LinearPMap`.

8. `Dispersion` (namespace `QM.Dispersion`): pairwise London dispersion between extended bodies; the energy per length
   of parallel wires and per area of parallel sheets (`London`), from the kernel integrals in
   `ForMathlib/Analysis/SpecialFunctions/LondonKernel`.

## `DFT/Scope`

The abstract theory of finite-dimensional functional theories (after Wang–Liebert–Penz–Schilling): a Hermitian `H₀` and
observables `B_i` on `𝕜^d`, densities `ρ_i = ⟨B_i⟩`, the ranges `B_p`, `B_e`, the functionals `F_p`, `F_e`, duality,
Hohenberg–Kohn and representability. It imports no other `DFT` folder; concrete theories import it and state themselves
as instances (`Lattice/KohnSham/Duality`: `latticeScope`; `Lattice/RDMFT/Scope`: `rdmftScope`).
Internal order: `Basic` → `Ranges` → `Functionals` → `Duality` → `Representability`; `HK` needs only `Basic`;
`Eigenstates` needs `Functionals` and `HK`; `Reduction`, `Purification` and `Qubits` (examples) need `Functionals`;
`Abelian` and `SpinChain` (the spin-chain instance, which has no folder of its own) need `Ranges`.

## `DFT/Lattice`: folder order (each folder may only import folders above it in this list)

Namespaces: `Basic` is in `DFT.Lattice`; every other folder `F` is in `DFT.Lattice.F` (`DFT.Lattice.HK`,
`DFT.Lattice.GenericHK`, `DFT.Lattice.KohnSham`, ...; the worked examples in `DFT.Lattice.Bridge.<Example>`). Files
that use another lattice folder `open` its namespace.

1. `Basic`: single-particle Hamiltonians, spectral facts
2. `HK`: many-body Hamiltonian and density on a configuration space (`HK/Basic`), Hohenberg–Kohn and its failures, gaps
3. `Fermions`: first and second quantization on lattices, Cauchy–Binet, the bridge to `QM/ManyBody/Fock`
4. `Genericity`: ingredients of the generic HK theorem (Krylov criterion, null sets, elimination, square certificates and plane, `GapLipschitz` and `Codimension`)
5. `StrongPotential`: strong-potential expansion, power sums, resolvent
6. `PathSum`: path sums, resonance, resonant point
7. `GenericHK`: the generic Hohenberg–Kohn theorem (`Main`) and its consequences (sign gauge, shortest-path signs, density dimension)
8. `KohnSham`: Kohn–Sham existence (via `DFT/Scope`), uniqueness, representability, the regularized iteration
9. `Spin`: spin-resolved and symmetric settings, the spin-DFT field form, Hubbard certificates
10. `RDMFT`: reduced-density-matrix functional theory (stabilizer criterion, counting, no Kohn–Sham scheme, the RDMFT scope)
11. `TDDFT`: lattice TDDFT (force balance, existence, global continuation, frozen densities, ensembles, spin, Kohn–Sham)
12. `Bridge`: worked examples connecting the above (square, frustrated square, triangle, Hubbard, two electrons)

## `DFT/Continuum`: folder order

Within a domain the first folder identifies the physical problem. The interval theory is in
`Line/GroundState`. One-particle density inversion on the ring lives in `Torus/GroundState`.
The time-dependent torus theory has two observables, `Torus/TimeDependent/Density`
and `Torus/TimeDependent/Current/Ring`. Domain-independent Hohenberg–Kohn, Lieb-functional and
v-representability results live in `General` (namespace `DFT.Continuum.General`). Its `FromLattice` module
imports `DFT/Lattice`. The homogeneous electron gas lives in `HEG`, with kinetic gradient
coefficients, the sharp static Lindhard response and screened exchange.

The public Lean namespaces follow the physical problem. For example:

| Theorem | Qualified name |
|---|---|
| Exact Kohn–Sham scheme on the interval | `DFT.Continuum.Line.GroundState.ks_exact` |
| Time-dependent density on the torus | `DFT.Continuum.Torus.TimeDependent.Density.inverse_problem_position_weak_spectral` |
| Prescribed current on the ring | `DFT.Continuum.Torus.TimeDependent.Current.Ring.prescribedCurrent` |

Within the line theory, `Box`, `Sine`, `Spectral` and `CollisionTrace` qualify their existing families
of definitions and lemmas. A proof folder such as `SpectralLimit` appears in the module import path.
General continuum results and methods on existing `QM` or `ForMathlib` objects use their owning namespaces.

**Line ground states.** Paths in this list are relative to `Line/GroundState`, in dependency order.

1. `Box` establishes one-particle HK, ground-state existence and v-representability. `Spectral`
   constructs interval orbitals. `Core` defines many-particle configurations and chambers.
2. `Free` treats free bosons and fermions. `Sine` gives the basis expansions on the cube.
   `H1` defines the shared weak-derivative and marginal machinery and proves N-representability.
3. `Existence`, `UCP` and `Symmetry` develop ground states, unique continuation and exchange sectors.
   `HK/Dirichlet` uses these results, followed by `Applications`, `KohnSham/Dirichlet` and `Regularity`.
4. `MeasurePotential` treats measure-valued potentials. `Neumann` uses this theory and the shared
   interval estimates to handle Neumann walls and H⁻¹ potentials. These yield the
   [Neumann HK theorem](../DFT/Continuum/Line/GroundState/HK/Neumann.lean).
5. `Neumann/Orbitals` builds the spectral and free-particle bounds used in Aufbau.
   `KohnSham/Neumann` contains the [exact Kohn–Sham scheme](../DFT/Continuum/Line/GroundState/KohnSham/Neumann/Exact.lean)
   and the [Aufbau theorem](../DFT/Continuum/Line/GroundState/KohnSham/Neumann/Aufbau.lean).

**Time-dependent density on the torus.** Paths here are relative to `Torus/TimeDependent/Density`.

1. Within `Momentum`, the order is `Basic`, `Krho`, `Damped`, `NLS`, `Regularity`, `Existence`, then
   [Theorem 2.6 in momentum space](../DFT/Continuum/Torus/TimeDependent/Density/Momentum/Main.lean).
2. `Literal`, `Model`, `Position` give the paper's Section 3 estimates, one-particle models and
   [the position-space theorem](../DFT/Continuum/Torus/TimeDependent/Density/Position/Main.lean).
3. `Interaction`, `Spectral`, `Direct`, `PlaneWave`, `SpectralLimit` construct the interacting
   evolution and prove [density representability by a spectral limit](../DFT/Continuum/Torus/TimeDependent/Density/SpectralLimit/Representability.lean).
4. `Viscosity` treats positive viscosity and `Spin` extends the construction to finite spin.
5. `Geometric` uses the momentum-space multiplication estimate to prove the
   [geometric inverse bound](../DFT/Continuum/Torus/TimeDependent/Density/Geometric/Inverse.lean)
   and convergence of its plane-wave compressions.

**Time-dependent current on the ring.** Within `Torus/TimeDependent/Current/Ring`, `Flow` defines
the current and feedback field. `Galerkin` constructs cutoff solutions and their limits. The
modules directly in `Ring` recover the laboratory vector potential and prove
[representability of a prescribed current](../DFT/Continuum/Torus/TimeDependent/Current/Ring/Representability.lean).

`QM/ManyBody/Torus` supplies torus operators, states, translations and gauge transformations,
including their action on current and kinetic energy. `ForMathlib/Analysis/Fourier` supplies
the Fourier primitive, weak product rule and Sobolev curves. The coordinate criterion for
differentiating an ℓ²-valued curve is in `ForMathlib/Analysis/Normed/Lp`.

Selected interval modules, with paths relative to `Line/GroundState`.

| File | Content |
|---|---|
| `H1/Test` | the test-class framework (below): `TestFam`, `IsWDT`, `dWT`, `H1T`, `DomTS`, `kinT`, `TestFam.HasChain` |
| `H1/Weak` | Dirichlet weak derivatives `IsWD` and `H1W`, `DomWS`, `kinW` (instances for `TestFam.all`) |
| `H1/Marginal` | one-particle and pair marginals `mF`, `hQ` on the cube, shared by measure potentials and Neumann walls |
| `UCP/Chain` | the chain rule with Dirichlet walls, `TestFam.hasChain_all` |
| `UCP/AbsW` | `|Φ|` for any test class with the chain rule (`TestFam.HasChain.abs`) |
| `UCP/CollisionTrace` | coordinate collision traces of weak Dirichlet states (via sine truncations) |
| `HK/Dirichlet/ChamberTrace` | weak derivatives on an ordering chamber (Dirichlet and collision traces remove the boundary terms) |
| `KohnSham/Dirichlet/Baire` | second differences `D2`, tents, and the closed nowhere-dense sets `D2Set` used by every meagreness proof |
| `MeasurePotential/PairLimit` | the sine truncations converge in `H¹`; limits for the interacting HK theorem |
| `MeasurePotential/InteractingHK` | Hohenberg–Kohn for interacting particles in measure potentials (`hk_meas_N`) |
| `MeasurePotential/ContinuousHK` | Hohenberg–Kohn along continuous directions (`hk_cont_dir`) |
| `Neumann/Weak` | Neumann weak derivatives `IsWDN` and `H1NW`, `DomNS`, `kinN` (instances for `TestFam.face`) |
| `Neumann/Chain` | the chain rule with Neumann walls, `TestFam.hasChain_face` |
| `Neumann/SizeBounds` | cosine truncations converge in `H¹`; `H¹` bounds on the (mixed) density |
| `Neumann/PairSmooth` | the pair-density term for smooth states |
| `HK/Neumann` | Hohenberg–Kohn with Neumann walls and `H⁻¹` potentials (`hkNH`, Corso's Theorem 2.9) |

### Design: weak derivatives against a test class

Dirichlet and Neumann walls differ only in the test functions used to define weak derivatives: all `C¹` functions
on the closed cube (`TestFam.all`; integration by parts then forces zero boundary values) versus `C¹` functions that
vanish on the faces `x_k ∈ {0, 1}` (`TestFam.face`; no boundary condition, so `H¹` of the cube). `TestFam` records
only what the proofs use: members are `C¹`, the class is closed under multiplication by `C¹` functions and under
relabelling of particles, and it contains the `C¹` functions with compact support in the open cube (`TestFam.loc`, used
for interior weak derivatives in unique continuation). Linearity, uniqueness, the product rule, half-space restriction
(`isWDT_halfL`), tensor products (`isWDT_tens`) and the Young chamber state are proved once for `IsWDT 𝒯`; the Dirichlet
objects (`IsWD`, `H1W`, `DomWS`, `kinW`) and the Neumann objects (`IsWDN`, `H1NW`, `DomNS`, `kinN`) are instances.
The chain rule for `|Φ|` does not follow from these axioms (it needs a wall-specific approximation: sine truncations
for Dirichlet, cosine truncations for Neumann), so it is a separate property `TestFam.HasChain`, proved per wall type
and taken as a hypothesis by the results that need it (`docs/SURPRISES.md`).

The folder order follows the true dependencies (constants used by proofs), not only the import lines. When a file needs
something from a folder further down a list, the thing it needs is in the wrong place: move it down, or move the
file up. Never import upwards.

## Where does a new file go?

1. Pure mathematics with no physics → `ForMathlib/<Mathlib area>/…`. Check Mathlib first.
2. Quantum mechanics or many-body theory that is not about densities as variables → `QM/…`. Check Physlib first.
3. Otherwise → `DFT/…`, in the lowest folder whose material it needs. Infrastructure shared by Dirichlet and Neumann
   walls goes into `Line/GroundState/H1` and is stated for a test class `𝒯`.

After adding a file: `lake exe mk_all`, then `python3 scripts/ci/gen_module_index.py` (regenerates `MODULES.md`).

## Checks (all run in CI, see `.github/workflows/blueprint.yml`)

| Check | Command |
|---|---|
| Build, root files import every module | `lake build ForMathlib QM DFT`, then `lake exe mk_all --check` |
| Axiom audit + self-test | `scripts/ci/check_axioms.sh`, `scripts/ci/test_axiom_check.sh` |
| Hygiene (forbidden constructs, duplicate names, heartbeat reasons, module docstrings, file and folder sizes) | `python3 scripts/ci/check_hygiene.py --strict` |
| Generated files reproducible | `scripts/ci/check_generated.sh` |
| Layering (library order, external-dependency allowlists, folder DAG) | `python3 scripts/ci/check_layers.py` |
| Module index up to date | `python3 scripts/ci/gen_module_index.py --check` |
| Main results exist and are in the blueprint | `python3 scripts/ci/check_main_results.py --strict --list f`, `lake exe checkdecls f` |
| Blueprint references | `lake exe checkdecls blueprint/lean_decls` |

## Versions

Lean and Mathlib versions are those of the pinned Physlib tag (`lakefile.toml`, `lean-toolchain`). See `AGENTS.md` §6.
