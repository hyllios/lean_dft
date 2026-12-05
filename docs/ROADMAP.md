# Research roadmap

**Updated 2026-12-05.** This page lists what is open and what to do next. Main theorems are listed in
[MAIN_RESULTS](MAIN_RESULTS.md) and proved in the blueprint. Detailed plans live in [proposals](proposals/),
and the dated history is in the [formalization log](formalization-log.md).

✅ complete · 🟡 partly proved · ⬜ open

| Track | ✅ Complete | 🟡 Partly proved | ⬜ Open |
|---|---|---|---|
| A · Quantum mechanics | A1–A7 | | |
| [B · Finite-mode many-body theory](#track-b) | B1–B6 | | B7 general generalized Pauli theorem |
| [C · Green’s functions](#track-c) | C1–C8 | | |
| [D · Density-functional theory](#track-d) | D0–D10 (including the D4 follow-up) | | |
| [E · Continuum operator theory](#track-e) | E1–E4 | | E5 stability of matter, E6 spherical integration, E7 relativistic |
| [F · Research frontier](#track-f) | F3, F5 | F1 semiclassical exchange, F2 limits, F4 Wilson’s argument | |
| [G · Superconductivity](#track-g) | G1–G3 | G4 adiabatic time scales | G5–G8 |
| [H · Wavefunction methods](#track-h) | H1–H4 | | H5–H6 |
| [I · Exact constraints of DFT](#track-i) | I2–I3 | I1 Janak and the derivative discontinuity | I4–I5 |
| J · Bands and topology | J1–J4 | | |
| [K · Exact lattice-model results](#track-k) | | K3 Marshall sign rule | K1, K2, K4 |
| [L · Response and correlation energies](#track-l) | L1–L2, L4 | L3 Casida and Thouless | |
| [M · Molecules and symmetry](#track-m) | M1 | M2 conical intersections, M3 Hellmann–Feynman | M4 |
| [N · Numerical analysis](#track-n) | N2 | N1 optimal damping | N3 |

Finished items are summarized under [Completed](#completed).

## Next

| # | Item | Next action |
|---|---|---|
| 1 | **F4 tier 2** | Prove strict positivity of the density at each nucleus for the molecular ground states of E4, then apply Wilson’s reconstruction. [Fermionic ground-state density](../QM/Schrodinger/HVZ/FermionicBinding.lean) · [Wilson hypotheses](../DFT/Continuum/Coulomb/Wilson.lean) |
| 2 | **Statements to approve** | The H4 CID counterexample is proved for the reduced CI matrices and awaits approval. Next draft statements, in order, are K1, the Roothaan part of N1 and the I1 gap decomposition. |
| 3 | **In parallel** | Derive the F1 screened coefficient from the polarization integrals and offer E3 to Physlib. |

## Open work by track

<a id="track-b"></a>

### B. Finite-mode many-body theory

- **B7 ⬜ General generalized Pauli theorem.** The equivalence between the Schubert tests and pure spectra for
  every particle number and dimension (`PureFermionCriterion`) remains open. Particle–hole duality reduces it to
  $3\leq N$ and $2N\leq d$, and every filling through seven orbitals is proved (B6). Both directions need a theorem
  that Mathlib lacks. Necessity needs the identification of the divided-difference coefficient with a pairing in the
  cohomology of the flag variety, together with nonempty intersection of Schubert varieties. Sufficiency needs the
  relative moment-polytope theorem and its branching multiplicities (Hilbert–Mumford, Kempf–Ness and highest-weight
  theory). Each is a library-scale project. The reductions to vertex polynomials and to generic flags are already
  proved. [Status notes](proposals/pauli-constraints-2026-12.md)

<a id="track-c"></a>

### C. Green’s functions and response

- **C5 ✅ Perturbation theory.** Exchange and GW derivatives are proved on a finite grid. The finite-system Matsubara
  Green's function has an absolutely convergent coupling expansion on a common disc for all imaginary times, with
  explicit coefficients through second order. The first-order coefficient is the imaginary-time integral of the
  connected correlation ⟨T V(u) A(τ) B⟩₀ − ⟨V⟩₀⟨A(τ)B⟩₀. The second-order coefficient sums the three placements of
  two ordered insertions and includes the partition-function corrections. For a free fermionic reference and a
  two-body interaction, Wick evaluation gives 4 connected labelled pairings at first order and 80 at second order.
  On a finite grid, Luttinger–Ward stationarity gives the fermionic Dyson equation. Independent variation of the
  screened interaction gives the screening Dyson equation as well. Both criteria hold in both directions.
  [Stationarity](../QM/Green/LuttingerWard.lean) · [Connected diagrams](../QM/Green/Wick/Matsubara.lean) · [Coupling expansion](../QM/Finite/MatsubaraCoupling.lean) · [Variational derivatives](../QM/Green/Variational.lean)
- **C7 ✅ Representability.** The gapless fixed-interaction uniqueness question is resolved by a counterexample.
  - **Gapless uniqueness.** For four particles on eight modes, two distinct diagonal fields at the same strictly repulsive density–density interaction give identical retarded Green matrices for the full equal-weight ground ensembles. Both charge gaps vanish. At mode 0 the occupation changes from ¾ to ¼. Uniqueness still holds with one particle or one hole under pair positivity. [Eight-mode counterexample](../QM/Green/GroundEdge/EqualWeightCollision.lean) · [One-particle proof](../QM/Green/GroundEdge/OneParticle.lean) · [One-hole proof](../QM/Green/GroundEdge/OneHole.lean) · [Four-mode diagonal case](../numerics/green/green_diagonal_collision.py)
  - **🟢 Zero-temperature sufficiency.** For any finite mode count and filling, Lean characterizes the Green’s functions of pure eigenstates and stationary ensembles of a Hermitian, number-conserving Hamiltonian. For pure states the particle and hole residues must fit in the adjacent sectors and obey the two sum rules for a pure-state one-body density matrix. For ensembles the transition amplitudes of all initial states must have the prescribed joint Gram matrices in a common set of final energy levels. [Pure residue criterion](../QM/Green/Representability/PureResidues.lean) · [Ensemble criterion](../QM/Green/Representability/GramCriterion.lean) · [Finite-temperature fixed-interaction test](../QM/Green/ThermalStability.lean)

  A selected ground state can give the same Green function for distinct fields. Removal and addition poles can interleave when the sector energies fail to be convex. [Selected-state counterexample](../QM/Green/GroundEdge/SelectedGround.lean) · [Charge-gap calculation](../numerics/green/green_fixed_w_gap.py)

<a id="track-d"></a>

### D. Density-functional theory

- **D2 ✅ Lattice Sham–Schlüter equation.** In a common gap, the occupied residues of the Dyson correction give the
  sitewise density error of a trial Kohn–Sham potential. On a differentiable fixed-particle-number branch, the static
  responses obey the Dyson equation. Inverting on zero-sum fields and subtracting the Hartree derivative gives
  the exchange–correlation kernel. [Density equation](../DFT/Lattice/KohnSham/ShamSchluter.lean) · [Static response](../DFT/Lattice/KohnSham/StaticResponse.lean)
- **D8 ✅ Ground-state DFT on the ring.** The spin-summed density of a many-particle H¹ state satisfies the Hoffmann–Ostenhof kinetic bound.
  Every periodic H⁻¹ potential has infinitesimal form bound with the same constant for every particle number. [Many-particle form bound](../DFT/Continuum/Torus/GroundState/ManyParticleForm.lean)
  Every unit-mass periodic H¹ density bounded away from zero has a representing potential, unique up to a constant. [One-particle inversion and uniqueness](../DFT/Continuum/Torus/GroundState/SobolevGroundState.lean)
  Every mass-N density with periodic H¹ square root has a normalized fermionic Slater trial state with that density and a kinetic bound affine in the square-root kinetic energy. [Fermionic trial states](../DFT/Continuum/Torus/GroundState/FermionicTrial.lean)
  For each strictly positive mass-N periodic H¹ density, the interacting Lieb dual objective attains its maximum at a mean-zero H⁻¹ potential.
  **D8b ✅** For a nonnegative Hermitian interaction of relative kinetic form bound below one, every maximizing potential represents that density by a finite ensemble of ground states. The spin-summed densities average exactly to the target, including for a degenerate ground space. [Ensemble theorem](../DFT/Continuum/Torus/GroundState/Ensemble.lean) · [Dual attainment](../DFT/Continuum/Torus/GroundState/DualAttainment.lean)
  **D8c ✅ Spinless Kohn–Sham theory.** For every N ≥ 1, each spinless ground-state density has a positive minimum. At fixed mass N the periodic H¹ densities represented by finite ground ensembles are exactly the strictly positive ones. Each has a unique mean-zero H⁻¹ potential, including at a degenerate Fermi level. Along every mass-zero variation h, the kinetic functional has derivative −⟨vₛ,h⟩. [Positivity](../DFT/Continuum/Torus/GroundState/PositiveDensity.lean) · [Representability](../DFT/Continuum/Torus/GroundState/SpinlessRepresentability.lean) · [Uniqueness](../DFT/Continuum/Torus/GroundState/KohnShamUniqueness.lean) · [Kinetic derivative](../DFT/Continuum/Torus/GroundState/KineticDerivative.lean)
- **D9 ✅ Finite-temperature DFT on the ring.**
  **D9a ✅** The interacting self-adjoint Hamiltonian on the antisymmetric spin-½ Hilbert space has compact resolvent. Its positive heat trace is finite in every Hilbert basis and obeys the free comparison bound at every positive temperature. [Hamiltonian](../DFT/Continuum/Torus/Thermal/Hamiltonian.lean) · [Heat trace](../DFT/Continuum/Torus/Thermal/GibbsTrace.lean)
  **D9b ✅** The Gibbs state has unit trace, trivial kernel and finite mean kinetic energy. It is the unique minimizing density operator for the Helmholtz functional over arbitrary orthonormal finite-kinetic ensembles, with value −log(Z)/β. [Uniqueness](../DFT/Continuum/Torus/Thermal/Uniqueness.lean) · [Canonical state](../DFT/Continuum/Torus/Thermal/CanonicalState.lean) · [Minimum](../DFT/Continuum/Torus/Thermal/Minimum.lean)
  **D9c ✅** The Gibbs densities are exactly the strictly positive periodic H¹ densities of mass N. Each determines a unique mean-zero H⁻¹ potential. At that density the Gibbs state attains the thermal constrained minimum, and every mass-zero variation h has derivative −⟨v,h⟩. Strict positivity characterizes the two-sided differentiability domain. [Density–potential theorem](../DFT/Continuum/Torus/Thermal/Correspondence.lean) · [Derivative](../DFT/Continuum/Torus/Thermal/Derivative.lean)

<a id="track-e"></a>

### E. Continuum operator theory

- **E3 follow-up.** Kato–Rellich part (iii), the abstract lower bound, is postponed until spectral calculus is
  available. Hardy’s inequality supplies the lower bounds in use.
- **E5 ⬜** Lieb–Thirring (Rumin's proof), Thomas–Fermi with Teller's theorem, and Lieb–Oxford. [Proposal](proposals/continuum-mean-field-2026-12.md)
- **E6 ⬜** Integration on spheres in ℝ³ for semiclassical exchange. Upstream target is Mathlib.
- **E7 ⬜** Dirac–Coulomb self-adjointness and the order-1/c² Pauli reduction. [Proposal](proposals/continuum-mean-field-2026-12.md)

<a id="track-f"></a>

### F. Research frontier

Keep at least one research-scale problem active.

- **F1 🟡 Semiclassical exchange.** The explicit Yukawa exchange coefficient tends to 7/81 when screening vanishes
  after the long-wavelength limit. Deriving that coefficient from the polarization integrals remains open.
  The numerics also reproduce 8/81 and 10/81. The tier 2 paper proof is planned in `../semiclassical-xc/`.
  [Weak-screening proof](../DFT/Continuum/HEG/ExchangeGradient/Yukawa.lean)
- **F2 🟡 Limits.** Refining the unit-ring mesh gives the continuum kinetic energy for each fixed Fourier mode and the
  continuum free-particle partition function for every β > 0. The Hohenberg–Kohn, Kohn–Sham and thermodynamic limits
  are open. [Fixed-mode limit](../QM/ManyBody/Torus/Ring/DiscreteKinetic.lean) · [Heat-trace limit](../QM/ManyBody/Torus/Ring/HeatTraceLimit.lean) · [Plan](proposals/periodic-2026-12.md)
- **F4 🟡 Wilson’s argument.** Tier 1 is proved conditionally. A density satisfying the cusp and positivity hypotheses
  determines the Coulomb Hamiltonian. Tier 2 is item 1 under [Next](#next). Real analyticity of the density away from
  the nuclei is a stronger, later question.

<a id="track-g"></a>

### G. Superconductivity and electron–phonon theory

- **G4 🟡 Adiabatic time scales.** Along a prescribed nuclear path with a uniformly gapped electronic eigenspace, the
  probability of leaving the band at the final time is at most `C/T²` for traversal time `T > 0`. The bound holds
  uniformly over normalized initial band states. The coupled Born–Oppenheimer dynamics remain open. [Leakage theorem](../QM/Finite/Adiabatic.lean)
- **G5–G8 ⬜** Migdal, Eliashberg, Mermin–Wagner and Kohn–Luttinger. [Plan](proposals/superconductivity-2026-12.md)

<a id="track-h"></a>

### H. Wavefunction methods

- **H5–H6 ⬜** MP2 (H5) and the Kohn–Luttinger anomaly at zero temperature (H6, research-scale).
  [Proposal](proposals/wavefunction-methods-2026-12.md)

<a id="track-i"></a>

### I. Exact constraints of DFT

- **I1 🟡 Janak's theorem.** Along a differentiable path of fractional occupations and orthonormal lattice
  orbitals, varying one occupation at unit speed gives its self-consistent Kohn–Sham eigenvalue as the energy
  derivative. The derivative-discontinuity contribution to the fundamental gap remains open.
  [Occupation derivative](../DFT/Lattice/KohnSham/Janak.lean)
- **I4–I5 ⬜** Uniform coordinate scaling (I4) and the von Weizsäcker bound (I5). [Proposal](proposals/exact-constraints-2026-12.md)

<a id="track-k"></a>

### K. Exact results for lattice models

- **K3 🟡 Marshall sign rule.** On a finite connected bipartite graph with strictly positive exchange couplings,
  the spin-½ Heisenberg ground state is unique in each fixed magnetization sector. Its normalized real coefficients satisfy
  `(-1)^|D∩A| u(D) > 0` for every down-spin configuration `D`. General spins and Lieb–Mattis ordering remain open.
  [Proof](../QM/ManyBody/Lattice/Marshall.lean)
- **K1, K2, K4 ⬜** Lieb's half-filled Hubbard theorem (K1), Nagaoka's theorem (K2), and the exact Hubbard dimer
  functional (K4). [Proposal](proposals/lattice-models-2026-12.md)

<a id="track-l"></a>

### L. Response theory and correlation energies

- **L3 🟡 Casida and Thouless.** At each positive frequency the stable RPA eigenspace is linearly isomorphic
  to the squared-frequency eigenspace of the symmetric Casida matrix. The inverse recovers both amplitudes.
  The Hartree–Fock second-variation milestone remains open. [Proof](../QM/ManyBody/Response/RingRiccati.lean)
- **L4 ✅** Finite-grid Luttinger–Ward stationarity (C5) and the lattice Sham–Schlüter and static response equations (D2) are proved. [Sham–Schlüter](../DFT/Lattice/KohnSham/ShamSchluter.lean) · [Response](../DFT/Lattice/KohnSham/StaticResponse.lean) · [Stationarity](../QM/Green/LuttingerWard.lean) · [Proposal](proposals/response-correlation-2026-12.md)

<a id="track-m"></a>

### M. Molecules and symmetry

- **M2 🟡 Conical intersections.** For real symmetric two-level Hamiltonians the levels coincide exactly when
  their diagonal entries agree and their coupling vanishes. Every continuous real unit upper eigenvector
  changes sign around the circular path enclosing the crossing. The higher-dimensional codimension theorem
  remains open. [Proof](../QM/Finite/ConicalIntersection.lean)
- **M3 🟡 Hellmann–Feynman.** For a finite-dimensional C² Hamiltonian, every unit eigenvector on a continuous,
  uniformly gapped eigenvalue branch extends locally to a normalized C² branch. The energy derivative is the
  expectation of the Hamiltonian derivative in that vector. Analytic perturbation at a simple level and
  continuum molecular forces remain open. [Lean proof](../QM/Finite/HellmannFeynman.lean)
- **M4 ⬜** The virial theorem. [Proposal](proposals/molecules-2026-12.md)

<a id="track-n"></a>

### N. Numerical analysis of electronic structure

- **N1 🟡 Optimal damping.** From every admissible finite-basis Hartree–Fock density, an exact damping step exists.
  The energies are nonincreasing, and every accumulation point satisfies the first-order inequality against every
  admissible density. Roothaan convergence remains open. [Lean proof](../QM/ManyBody/SCF/OptimalDamping.lean)
- **N3 ⬜** Basis-set convergence rates from the Kato cusp (research-scale). [Proposal](proposals/numerical-analysis-2026-12.md)

<a id="completed"></a>

## Completed

| Track | Results | Where |
|---|---|---|
| A | A1 states and Born rule (Physlib bridge) · A2 evolution, adiabatic theorem · A3 Schmidt · A4 spins, angular momentum, 3j/6j/9j, spherical harmonics with the addition theorem · A5 Slater determinants · A6 Kato cusps, Kato’s theorem, Steiner’s density cusp · A7 Jacobi matrices, Sturm oscillation, Courant’s nodal bound | `QM/Finite`, `QM/AngularMomentum`, `QM/Schrodinger`, `ForMathlib/Analysis/SturmLiouville` |
| B | B1 Fock space and CAR · B2 RDMs and N-representability · B3 Wick, Hartree–Fock, Lieb’s principle, no unfilled shells · B4 Gibbs states, KMS, Gibbs variational principle · B5 Borland–Dennis, pinning and quasipinning · B6 generalized Pauli constraints at every filling through seven orbitals and with at most two particles or holes in any dimension | `QM/ManyBody`, `QM/Finite`, `QM/Green/GibbsState` · [B6 criterion](../QM/ManyBody/Klyachko/SmallDimensions.lean) |
| C | C1 retarded, advanced, greater, lesser and time-ordered functions · C2 self-energy and moments · C3 Galitskii–Migdal, Koopmans, quasiparticle poles · C4 Matsubara formalism · C5 Matsubara coupling and connected Wick diagrams through second order, finite-grid Luttinger–Ward and GW stationarity · C6 four-time function with exchange antisymmetry, Lehmann expansion and two-body density at equal times, thermal f-sum rule, Kubo response, fluctuation–dissipation · C7 finite-mode pure-state and ensemble N-representability, fixed-interaction uniqueness at the edges and a gapless counterexample at intermediate filling, thermal uniqueness, stability and round-trip test, bosonic quartic moments and the exact range and inverse branches of the fermionic quartic integral · C8 Matsubara samples determine residues at known poles, and five frequencies exclude a positive three-pole fit for the Hubbard atom | `QM/Green` · [C5 Wick diagrams](../QM/Green/Wick/Matsubara.lean) · [C5 stationarity](../QM/Green/LuttingerWard.lean) · [C6 four-time function](../QM/Green/TwoParticle.lean) · [Kubo](../QM/Finite/Kubo.lean) · [Fluctuation–dissipation](../QM/Finite/FluctuationDissipation.lean) · [C7 fixed-interaction proof](../QM/Green/FixedInteraction.lean) · [C7 gapless counterexample](../QM/Green/GroundEdge/EqualWeightCollision.lean) · [C7 fermionic integral](../QM/Green/FermionicQuartic.lean) · [C8 residues](../QM/Green/MatsubaraSamples.lean) · [C8 exclusion](../QM/Green/TwoMode/MatsubaraFit.lean) |
| D | D0 lattice and line DFT · D1 adiabatic connection, Hartree subtraction and fractional particle number as lower convex envelope · D2 occupied-residue Sham–Schlüter equation and static response · D3 fixed-$N$ ensembles and quasi-free states realize the same one-body matrices, with sharp $N$ exactly for idempotents · D4 unified scope framework, including fixed-spectrum purification and the pure-state density as an equivariant moment map · D5 Neumann walls and H⁻¹ potentials (Corso) · D6 torus TDDFT inverse problem · D7 ring current representability (D6–D7 with Stefano Pittalis) · D8 ground-state and spinless Kohn–Sham density inversion on the ring · D9 canonical Gibbs variational principle and density–potential correspondence on the ring · D10 free fermions on unit tori, with filled shells of constant density and C(g,r)-fold open shells | `DFT` · [D2](../DFT/Lattice/KohnSham/ShamSchluter.lean) · [D4 purification](../DFT/Scope/WeightedPurification.lean) · [D4 moment map](../DFT/Scope/MomentMap.lean) · [D1 coupling integral](../DFT/Lattice/KohnSham/AdiabaticConnection.lean) · [D1 fractional N](../DFT/Lattice/KohnSham/FractionalNumber.lean) · [D3](../DFT/Lattice/RDMFT/QuasiFree.lean) · [D8](../DFT/Continuum/Torus/GroundState/SpinlessRepresentability.lean) · [D9](../DFT/Continuum/Torus/Thermal/Correspondence.lean) · [D10 filled shells](../QM/ManyBody/Torus/FilledShell.lean) · [D10 open shells](../QM/ManyBody/Torus/OpenShell.lean) |
| E | E1–E2 unbounded spectral theorem and Stone, upstream in PhyslibAlpha · E3 Hardy, Kato–Rellich, Coulomb and molecular self-adjointness · E4 HVZ in the unrestricted and spinless fermionic sectors, binding for total nuclear charge above $N-1$ with the density cusp at each nucleus, min–max eigenvalues with multiplicity | `ForMathlib/Analysis/Hardy`, `QM/Schrodinger` · [E4 HVZ](../QM/Schrodinger/HVZ/FermionicUpper.lean) · [E4 binding](../QM/Schrodinger/HVZ/FermionicBinding.lean) · [E4 min–max](../QM/Schrodinger/HVZ/MolecularMinMax.lean) |
| F | F3 ensemble-only densities, with criteria and the triangle, four-site and cuboctahedron examples · F5 unit ring with flux, where a nearest-integer plane wave is the ground state, the energy has period one and crossing modes carry opposite currents | `DFT/Lattice/Degeneracy`, blueprint `unified` · [F5](../QM/ManyBody/Torus/Ring/Flux.lean) |
| G | G1 generalized density matrix with $0\leq\Gamma\leq I$, antisymmetric pairing block, Nambu Green matrix equal to the BdG resolvent · G2 η-pair off-diagonal order, $2\nu(1-\nu)$ per site · G3 minimal coupling via lattice Peierls phases and periodic gauge shifts on the ring | [G1 pairing](../QM/ManyBody/Pairing.lean) · [G1 Nambu](../QM/Green/TwoMode/Nambu.lean) · [G2](../QM/ManyBody/EtaPairing.lean) · [G3 lattice](../QM/Finite/Peierls.lean) · [G3 ring](../QM/ManyBody/Torus/Ring/MagneticForm.lean) |
| H | H1 Slater–Condon rules · H2 Brillouin's theorem · H3 CC = FCI, with T ↦ e^T Φ a bijection onto intermediately normalized states · H4 size consistency of CC for noninteracting subsystems | [H1](../QM/ManyBody/Wavefunction/SlaterCondon.lean) · [H2](../QM/ManyBody/Wavefunction/Brillouin.lean) · [H3](../QM/ManyBody/Wavefunction/Exponential.lean) · [H4](../QM/ManyBody/Wavefunction/SizeConsistency.lean) |
| I | I2 $T_c \ge 0$ and $U_c \le E_c \le 0$ at fixed lattice density · I3 collinear spin scaling of lattice exchange, including fractional occupations | [I2](../DFT/Lattice/KohnSham/AdiabaticConnection.lean) · [I3](../DFT/Lattice/KohnSham/SpinScaling.lean) |
| J | J1 Bloch block-diagonalization, so the Γ-point supercell equals the k-grid · J2 exponential decay of gapped density matrices · J3 integer lattice Chern number · J4 frame-independent Berry phase as a sum of Wannier centres, zero or π for the SSH chain | [J1](../QM/Finite/Bands/Bloch.lean) · [J2](../QM/Finite/Bands/Nearsightedness.lean) · [J3](../QM/Finite/Topology/LatticeChern.lean) · [J4 Berry phase](../QM/Finite/Topology/DiscreteBerryPhase.lean) · [J4 Wannier](../QM/Finite/Topology/WannierCentre.lean) · [J4 SSH](../QM/Finite/Topology/SSH.lean) |
| L | L1 ACFD correlation energy from a zero-temperature fluctuation–dissipation theorem · L2 RPA = ring-CCD, with a unique contractive Riccati solution giving the plasmon energy · L4 Luttinger–Ward stationarity and the lattice Sham–Schlüter equation | [L1 ACFD](../DFT/Lattice/KohnSham/ACFD.lean) · [L1 response](../QM/Finite/ImaginaryResponse.lean) · [L2](../QM/ManyBody/Response/RingRiccati.lean) |
| M | M1 Kramers degeneracy at every odd spin-½ particle count | [M1](../QM/Finite/Kramers.lean) |
| N | N2 Ritz monotonicity, ground-energy error from the distance to the trial space, Temple and Kato–Temple bounds | [Ritz](../QM/Finite/Galerkin/Ritz.lean) · [Ground error](../QM/Finite/Galerkin/GroundError.lean) · [Residual](../QM/Finite/Galerkin/Residual.lean) |

## How we work

- **Miguel:** writes or approves definitions and statements, and reviews the statement diffs before merging
  ([AGENTS §4](AGENTS.md)).
- **Agents:** prove, one folder each, registered in [LOCKS](LOCKS.md). Lean builds run in sequence on the shared host
  ([build notes](../README.md#building)).
- **Weekly:** refactor, deduplicate and upstream (`ForMathlib` → Mathlib, `QM` → PhyslibAlpha). **On each Physlib release:**
  bump and rerun all checks (AGENTS §6). **Monthly:** summary and a decision on papers.
- **Scope:** finite-dimensional results move fast with Mathlib. Continuum operator theory is built with Physlib rather
  than duplicated. Limit theorems connect the two.
- **Roadmap upkeep:** keep this page short. When an item is finished, add one line to the [log](formalization-log.md),
  move it to *Completed*, and delete its proposal (it remains in git history).
