# Research roadmap

**Updated 2026-12-06.** This page lists what is open and what to do next. Main theorems are listed in
[MAIN_RESULTS](MAIN_RESULTS.md) and proved in the blueprint. Detailed plans live in [proposals](proposals/),
and the dated history is in the [formalization log](formalization-log.md).

| Track | 🟡 Partly proved | ⬜ Open |
|---|---|---|
| [B · Finite-mode many-body theory](#track-b) |  | B7 general generalized Pauli theorem |
| [E · Continuum operator theory](#track-e) |  | E3 lower-bound follow-up, E5 stability of matter, E6 spherical integration, E7 relativistic |
| [F · Research frontier](#track-f) | F1 semiclassical exchange, F2 limits, F4 Wilson’s argument |  |
| [G · Superconductivity](#track-g) | G4 adiabatic time scales | G5–G8 |
| [H · Wavefunction methods](#track-h) |  | H5–H6 |
| [K · Exact lattice-model results](#track-k) | K3 Marshall sign rule | K1, K2, K4 |
| [L · Response and correlation energies](#track-l) | L3 Casida and Thouless |  |
| [M · Molecules and symmetry](#track-m) | M2 conical intersections, M3 Hellmann–Feynman | M4 |
| [N · Numerical analysis](#track-n) | N1 optimal damping | N3 |

## Next

| # | Item | Next action |
|---|---|---|
| 1 | **F4 tier 2** | Prove strict positivity of the density at each nucleus for the molecular ground states of E4, then apply Wilson’s reconstruction. [Fermionic ground-state density](../QM/Schrodinger/HVZ/FermionicBinding.lean) · [Wilson hypotheses](../DFT/Continuum/Coulomb/Wilson.lean) |
| 2 | **Statements to approve** | The H4 CID counterexample is proved for the reduced CI matrices and awaits approval. The next draft statements are K1 and the Roothaan part of N1. |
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
  remove it from this roadmap, and delete its proposal (it remains in git history).
