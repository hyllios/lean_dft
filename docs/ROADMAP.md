# Research roadmap

**Updated 2026-12-05.** This page lists what is done and what to do next. Main theorems are listed in
[MAIN_RESULTS](MAIN_RESULTS.md) and proved in the blueprint. Detailed plans live in [proposals](proposals/),
and the dated history is in the [formalization log](formalization-log.md#roadmap-milestones-2026-11-25--2026-12-04).

✅ complete · 🟡 partly proved · ⬜ open

| Track | ✅ Complete | 🟡 Partly proved | ⬜ Open |
|---|---|---|---|
| [A · Quantum mechanics](#track-a) | A1–A7 | | |
| [B · Finite-mode many-body theory](#track-b) | B1–B6 | | B7 general generalized Pauli theorem |
| [C · Green’s functions](#track-c) | C1–C4, C6 two-particle response, C8 | C5 perturbation theory, C7 representability | |
| [D · Density-functional theory](#track-d) | D0–D1, D3–D7, D10 free fermion shells | D4 follow-up, D8 ground-state and D9 finite-temperature DFT on the ring | D2 |
| [E · Continuum operator theory](#track-e) | E1–E2 (upstream), E3, E4 HVZ and molecular ground states | | E5 stability of matter, E6, E7 relativistic |
| [F · Research frontier](#track-f) | F3, F5 | F1 semiclassical exchange, F2 limits, F4 Wilson’s argument | |
| [G · Superconductivity](#track-g) | G1 finite-mode Nambu–Gor’kov theory, G2 η-pair order, G3 minimal coupling | G4 adiabatic time scales | G5–G8 |
| [H · Wavefunction methods](#track-h) | H1 Slater–Condon, H2 Brillouin, H3 CC = FCI, H4 size consistency | | H5–H6 |
| [I · Exact constraints of DFT](#track-i) | I2 signs of the correlation components, I3 spin scaling of exchange | I1 Janak and the derivative discontinuity | I4–I5 |
| [J · Bands and topology](#track-j) | J1 Bloch and k-points, J2 nearsightedness, J3 lattice Chern number, J4 Berry-phase polarization | | |
| [K · Exact lattice-model results](#track-k) | | K3 Marshall sign rule | K1, K2, K4 |
| [L · Response and correlation energies](#track-l) | L1 ACFD, L2 RPA = ring-CCD | L3 Casida and Thouless | L4 |
| [M · Molecules and symmetry](#track-m) | M1 Kramers degeneracy | M2 conical intersections, M3 Hellmann–Feynman | M4 |
| [N · Numerical analysis](#track-n) | N2 Galerkin and residual eigenvalue bounds | N1 optimal damping | N3 |

## Next

| # | Item | Next action |
|---|---|---|
| 1 | **C7 paper** | Miguel reviews thermal uniqueness (B4.9–B4.10) and the local Green’s function (L.1–L.3), and decides between distance fits at L = 6 and the round-trip test alone. [Paper plan](proposals/green-paper-plan-2026-11.md) |
| 2 | **F4 tier 2** | Prove strict positivity of the density at each nucleus for the molecular ground states of E4, then apply Wilson’s reconstruction. [Fermionic ground-state density](../QM/Schrodinger/HVZ/FermionicBinding.lean) · [Wilson hypotheses](../DFT/Continuum/Coulomb/Wilson.lean) |
| 3 | **In parallel** | Derive the F1 screened coefficient from the polarization integrals and offer E3 to Physlib. |
| 4 | **New tracks H–N** | L1–L2, H1–H4, J1–J4 and M1 are done. The H4 CID counterexample is proved for the reduced CI matrices and its statement awaits Miguel's approval. Miguel approves the next draft statements, in the proposed order K1, then the Roothaan part of N1 and the I1 gap decomposition. Each track has a proposal with draft statements. |

## Open work by track

<a id="track-a"></a>

### A. Quantum mechanics: complete

Finite-dimensional QM, angular momentum and spherical harmonics (with the addition theorem), Kato cusp conditions and
Steiner’s density cusp, Sturm oscillation and Courant’s nodal bound on the interval. Nothing open.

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

- **C5 🟡 Perturbation theory.** Exchange and GW derivatives are proved on a finite grid. The finite-system Matsubara
  Green's function has an absolutely convergent coupling expansion on a common disc for all imaginary times, with
  normalization proved through second order. The first-order coefficient is the imaginary-time integral of the
  connected correlation ⟨T V(u) A(τ) B⟩₀ − ⟨V⟩₀⟨A(τ)B⟩₀. Open: the second-order term, Wick evaluation of these
  terms into Feynman diagrams, and Luttinger–Ward stationarity. [Coupling expansion](../QM/Finite/MatsubaraCoupling.lean) · [Variational derivatives](../QM/Green/Variational.lean)
- **C6 ✅ Two-particle response.** The four-time fermionic Green’s function has exchange antisymmetry, a stationary
  Lehmann expansion, and equal-time value given by the negative two-body density matrix. The thermal f-sum rule is proved.
  Kubo linear response is proved for continuous drives, including the retarded convolution in stationary states.
  At thermal equilibrium, detailed balance relates the ordered correlation to the susceptibility at each energy gap. [Four-time function](../QM/Green/TwoParticle.lean) ·
  [Thermal f-sum rule](../QM/Finite/Matsubara.lean) · [Kubo formula](../QM/Finite/Kubo.lean) ·
  [Fluctuation–dissipation](../QM/Finite/FluctuationDissipation.lean)
- **C7 🟡 Representability.** Open questions: gapless equal-weight uniqueness for intermediate fillings, sufficient conditions
  beyond two modes, and the fermionic integral of R6. Do not require removal poles below addition poles: that amounts to
  convexity of `E(N)`, which is false in general (`numerics/green/green_fixed_w_gap.py`).
  Selected ground states can have the same Green function for distinct fields. For interactions positive
  on antisymmetric pairs, the full equal-weight ensemble determines the field with one particle or one hole.
  [Paper-to-Lean guide](papers/green-representability.md)

<a id="track-d"></a>

### D. Density-functional theory

- **D2 ⬜** Sham–Schlüter equation on the lattice, relating Kohn–Sham and interacting response through f_xc.
- **D4 follow-up 🟡 Weighted-ensemble purification.** Fixing the auxiliary marginal in the doubled pure-state search
  gives the ensemble functional at its prescribed spectrum, including repeated and zero weights. Lie-algebra scopes
  with moment maps (§VIII) remain open. [Lean proof](../DFT/Scope/WeightedPurification.lean)
- **D8 🟡 Ground-state DFT on the ring.** One-particle inversion for positive C² densities is proved. Many-particle ensemble representability and Kohn–Sham uniqueness remain open. [One-particle theorem](../DFT/Continuum/Torus/GroundState/Inversion.lean)
- **D9 🟡 Finite-temperature DFT on the ring.** The free one-particle heat trace converges at every positive inverse temperature and the Gibbs density is one. The interacting canonical problem remains open. [Free-ring proof](../QM/ManyBody/Torus/Ring/Thermal.lean)

<a id="track-e"></a>

### E. Continuum operator theory

- **E3 follow-up.** Kato–Rellich part (iii), the abstract lower bound, is postponed until spectral calculus is
  available. Hardy’s inequality supplies the lower bounds in use.
- **E4 ✅ HVZ and molecular ground states.** In the unrestricted and spinless fermionic sectors,
  the essential spectrum starts at the residual ion’s ground energy. Total nuclear charge greater
  than $N-1$ gives strict binding and a normalized ground state with the density cusp at each
  distinct nucleus. Every min–max level gives the corresponding bound eigenvalue with multiplicity,
  or the sector ionization threshold once those levels are exhausted. [Fermionic HVZ](../QM/Schrodinger/HVZ/FermionicUpper.lean) · [Binding](../QM/Schrodinger/HVZ/FermionicBinding.lean) · [Min–max](../QM/Schrodinger/HVZ/MolecularMinMax.lean)
- **E5 ⬜** Lieb–Thirring (Rumin's proof), Thomas–Fermi with Teller's theorem, and Lieb–Oxford. [Proposal](proposals/continuum-mean-field-2026-12.md)
- **E6 ⬜** Integration on spheres in ℝ³ for semiclassical exchange. Upstream target: Mathlib.
- **E7 ⬜** Dirac–Coulomb self-adjointness and the order-1/c² Pauli reduction. [Proposal](proposals/continuum-mean-field-2026-12.md)

<a id="track-f"></a>

### F. Research frontier

Keep at least one research-scale problem active.

- **F1 🟡 Semiclassical exchange.** The explicit Yukawa exchange coefficient tends to 7/81 when screening vanishes
  after the long-wavelength limit. Deriving that coefficient from the polarization integrals remains open.
  The numerics also reproduce 8/81 and 10/81. The tier 2 paper proof is planned in `../semiclassical-xc/`.
  [Weak-screening proof](../DFT/Continuum/HEG/ExchangeGradient/Yukawa.lean)
- **F2 🟡 Limits.** Refining the unit-ring mesh gives the continuum kinetic energy for each fixed Fourier mode and the continuum free-particle partition function for every β > 0.
  The Hohenberg–Kohn, Kohn–Sham and thermodynamic limits are open. [Fixed-mode limit](../QM/ManyBody/Torus/Ring/DiscreteKinetic.lean) · [Heat-trace limit](../QM/ManyBody/Torus/Ring/HeatTraceLimit.lean) · [Plan](proposals/periodic-2026-12.md)
- **F4 🟡 Wilson’s argument.** Tier 1 is proved conditionally: a density satisfying the cusp and positivity hypotheses
  determines the Coulomb Hamiltonian. Tier 2 is item 2 under [Next](#next). Real analyticity of the density away from
  the nuclei is a stronger, later question.

<a id="track-g"></a>

### G. Superconductivity and electron–phonon theory

- **G3 ✅ Minimal coupling.** Local site phases unitarily conjugate the finite lattice Peierls Hamiltonian, preserving its spectrum and the phase around every closed walk. On the unit ring, a periodic real C¹ phase preserves the many-body H¹ domain and the magnetic kinetic form under the shift A ↦ A + χ′. [Lattice proof](../QM/Finite/Peierls.lean) · [Ring proof](../QM/ManyBody/Torus/Ring/MagneticForm.lean)
- **G4 🟡 Adiabatic time scales.** Along a prescribed nuclear path with a uniformly gapped electronic eigenspace, the probability of leaving the band at the final time is at most `C/T²` for traversal time `T > 0`. The bound holds uniformly over normalized initial band states. The coupled Born–Oppenheimer dynamics remain open. [Leakage theorem](../QM/Finite/Adiabatic.lean)
- **G5–G8 ⬜** Migdal, Eliashberg, Mermin–Wagner and Kohn–Luttinger. [Plan](proposals/superconductivity-2026-12.md)

<a id="track-h"></a>

### H. Wavefunction methods (proposed 2026-12-04)

- **H1 ✅ Slater–Condon rules.** Matrix elements of a general one- and two-body Hamiltonian between determinants that
  differ by zero, one or two orbitals, and vanishing beyond two. [Proof](../QM/ManyBody/Wavefunction/SlaterCondon.lean)
- **H2 ✅ Brillouin's theorem.** At a stationary point of the Hartree–Fock energy under unitary orbital rotations, every
  singly excited determinant has zero Hamiltonian matrix element with the reference, so the Fock matrix has vanishing
  occupied–virtual block. [Proof](../QM/ManyBody/Wavefunction/Brillouin.lean)
- **H3 ✅ CC = FCI.** Excitation operators commute and are nilpotent, the map T ↦ e^T Φ is a bijection from the cluster
  space onto intermediately normalized N-particle states, and the projected CC equations are equivalent to the
  Schrödinger equation. [Proof](../QM/ManyBody/Wavefunction/Exponential.lean)
- **H4 ✅ Size consistency.** For two noninteracting subsystems on disjoint orbitals, e^(T_A+T_B) Φ is an eigenstate
  with energy E_A + E_B. CID fails for two Hubbard dimers (reduced CI matrices, statement pending approval).
  [Proof](../QM/ManyBody/Wavefunction/SizeConsistency.lean)
- **Open.** MP2 (H5) and the Kohn–Luttinger anomaly at zero temperature (H6, research-scale).
  [Proposal](proposals/wavefunction-methods-2026-12.md)

<a id="track-i"></a>

### I. Exact constraints of DFT (proposed 2026-12-04)

- **I1 🟡 Janak's theorem.** Along a differentiable path of fractional occupations and orthonormal lattice
  orbitals, varying one occupation at unit speed gives its self-consistent Kohn–Sham eigenvalue as the energy
  derivative. The derivative-discontinuity contribution to the fundamental gap remains open.
  [Occupation derivative](../DFT/Lattice/KohnSham/Janak.lean)
- **I2 ✅ Signs of the correlation components.** At fixed lattice density, every pair of kinetic and interacting
  minimizing ensembles satisfies $T_c \ge 0$ and $U_c \le E_c \le 0$. [Proof](../DFT/Lattice/KohnSham/AdiabaticConnection.lean)
- **Open.** Uniform coordinate scaling (I4) and the von Weizsäcker bound (I5). [Proposal](proposals/exact-constraints-2026-12.md)

<a id="track-j"></a>

### J. Band theory, nearsightedness and topology: complete

- **J1 ✅ Bloch and k-points.** The Fourier matrix is unitary and block-diagonalizes every translation-invariant
  Hamiltonian into the Bloch matrices h(k). For Hermitian H and every function f, tr f(H) = Σ_k tr f(h(k)), so the
  Γ-point supercell equals the k-grid on (ℤ/L)ᵈ. [Proof](../QM/Finite/Bands/Bloch.lean)
- **J2 ✅ Nearsightedness.** A gapped Hermitian matrix with hopping range r and spectrum in [-K, K] has a
  zero-temperature density matrix with |P_xy| ≤ C e^{-γ d(x,y)}, where C and γ > 0 depend only on K, the gap and r.
  The proof uses a Bernstein-type polynomial approximation of the step, with no contour integral and no degree bound
  on the graph. [Proof](../QM/Finite/Bands/Nearsightedness.lean)
- **J3 ✅ Lattice Chern number.** For nonzero neighboring frame-overlap determinants, the sum of principal plaquette
  logarithms divided by 2πi is an integer and depends only on the occupied projectors.
  [Proof](../QM/Finite/Topology/LatticeChern.lean)
- **J4 ✅ Berry-phase polarization.** [Completed results](#j4-complete) · [Track proposal and approvals](proposals/bands-topology-2026-12.md)

<a id="track-k"></a>

### K. Exact results for lattice models (proposed 2026-12-04)

- **K3 🟡 Marshall sign rule.** On a finite connected bipartite graph with strictly positive exchange couplings,
  the spin-½ Heisenberg ground state is unique in each fixed magnetization sector. Its normalized real coefficients satisfy
  `(-1)^|D∩A| u(D) > 0` for every down-spin configuration `D`. General spins and Lieb–Mattis ordering remain open.
  [Proof](../QM/ManyBody/Lattice/Marshall.lean)
- **Open.** Lieb's half-filled Hubbard theorem (K1), Nagaoka's theorem (K2), and the exact Hubbard dimer functional (K4).
  [Proposal](proposals/lattice-models-2026-12.md)

<a id="track-l"></a>

### L. Response theory and correlation energies (proposed 2026-12-04)

- **L1 ✅ ACFD.** On the lattice, if each coupling has a nondegenerate ground state at the fixed density, the correlation
  energy is the coupling and imaginary-frequency integral of the interaction-weighted change in the density response.
  It rests on a zero-temperature fluctuation–dissipation theorem in imaginary frequency.
  [ACFD](../DFT/Lattice/KohnSham/ACFD.lean) · [Fluctuation–dissipation](../QM/Finite/ImaginaryResponse.lean)
- **L2 ✅ RPA = ring-CCD.** For a stable RPA problem the ring-CCD Riccati equation has exactly one symmetric solution
  with ‖T‖ < 1, and its energy ½ tr(BT) equals the plasmon formula ½(Σ Ω − tr A). [Proof](../QM/ManyBody/Response/RingRiccati.lean)
- **L3 🟡 Casida and Thouless.** At each positive frequency the stable RPA eigenspace is linearly isomorphic
  to the squared-frequency eigenspace of the symmetric Casida matrix. The inverse recovers both amplitudes.
  The Hartree–Fock second-variation milestone remains open. [Proof](../QM/ManyBody/Response/RingRiccati.lean)
- **Open.** L4 collects the Sham–Schlüter (D2) and Luttinger–Ward (C5) items. [Proposal](proposals/response-correlation-2026-12.md)

<a id="track-m"></a>

### M. Molecules and symmetry (proposed 2026-12-04)

- **M1 ✅ Kramers degeneracy.** A self-adjoint Hamiltonian commuting with time reversal has even-dimensional
  eigenspaces when time reversal squares to minus one. For spin-½ particles this holds at every odd particle count.
  [Proof](../QM/Finite/Kramers.lean)
- **M2 🟡 Conical intersections.** For real symmetric two-level Hamiltonians the levels coincide exactly when
  their diagonal entries agree and their coupling vanishes. Every continuous real unit upper eigenvector
  changes sign around the circular path enclosing the crossing. The higher-dimensional codimension theorem
  remains open. [Proof](../QM/Finite/ConicalIntersection.lean)
- **M3 🟡 Hellmann–Feynman.** For a finite-dimensional C² Hamiltonian, every unit eigenvector on a continuous,
  uniformly gapped eigenvalue branch extends locally to a normalized C² branch. The energy derivative is the
  expectation of the Hamiltonian derivative in that vector. Analytic perturbation at a simple level and
  continuum molecular forces remain open. [Lean proof](../QM/Finite/HellmannFeynman.lean)
- **Open.** The virial theorem (M4). [Proposal](proposals/molecules-2026-12.md)

<a id="track-n"></a>

### N. Numerical analysis of electronic structure (proposed 2026-12-04)

- **N2 ✅ Galerkin and residual bounds.** Nested trial spaces lower the ordered Ritz energies. The lowest Ritz
  error is at most the spectral spread times the squared distance of a ground eigenvector from the trial space.
  Temple and Kato–Temple bounds enclose an energy using a unit trial vector's residual and a spectral gap.
  [Ritz values](../QM/Finite/Galerkin/Ritz.lean) · [Ground-energy error](../QM/Finite/Galerkin/GroundError.lean) · [Residual bounds](../QM/Finite/Galerkin/Residual.lean)
- **N1 🟡 Optimal damping.** From every admissible finite-basis Hartree–Fock density, an exact damping step exists.
  The energies are nonincreasing, and every accumulation point satisfies the first-order inequality against every
  admissible density. Roothaan convergence remains open. [Lean proof](../QM/ManyBody/SCF/OptimalDamping.lean)
- **Open.** Basis-set convergence rates from the Kato cusp (N3, research-scale). [Proposal](proposals/numerical-analysis-2026-12.md)

## Completed

| Track | Results | Where |
|---|---|---|
| A | A1 states and Born rule (Physlib bridge) · A2 evolution, adiabatic theorem · A3 Schmidt · A4 spins, angular momentum, 3j/6j/9j, spherical harmonics · A5 Slater determinants · A6 Kato cusps, Kato’s theorem, Steiner’s density cusp · A7 Jacobi matrices, Sturm–Liouville, Courant | `QM/Finite`, `QM/AngularMomentum`, `QM/Schrodinger`, `ForMathlib/Analysis/SturmLiouville` |
| B | B1 Fock space and CAR · B2 RDMs and N-representability · B3 Wick, Hartree–Fock, Lieb’s principle, no unfilled shells · B4 Gibbs states, KMS, Gibbs variational principle · B5 Borland–Dennis, pinning and quasipinning · B6 generalized Pauli constraints at every filling through seven orbitals and with at most two particles or holes in any dimension ([criterion](../QM/ManyBody/Klyachko/SmallDimensions.lean)) | `QM/ManyBody`, `QM/Finite`, `QM/Green/GibbsState` |
| C | C1 retarded, advanced, greater, lesser and time-ordered functions · C2 self-energy and moments · C3 Galitskii–Migdal, Koopmans, quasiparticle poles · C4 Matsubara formalism · C7 parts: one- and two-mode representability, fixed-interaction uniqueness, thermal uniqueness, stability and round-trip test, quartic moments | `QM/Green`, [paper guide](papers/green-representability.md) |
| C8 | Exact Matsubara samples determine residues at known poles. Five positive frequencies exclude a positive three-pole fit for either diagonal of the one-particle Hubbard atom. | [Residue uniqueness](../QM/Green/MatsubaraSamples.lean) · [Hubbard exclusion](../QM/Green/TwoMode/MatsubaraFit.lean) |
| D | D0 lattice and line DFT · D4 unified scope framework (Schilling et al.) · D5 Neumann walls and H⁻¹ potentials (Corso) · D6 torus TDDFT inverse problem · D7 ring current representability (D6–D7: Stefano Pittalis) | `DFT` |
| D1 | At fixed lattice density the energy is concave and Lipschitz in the coupling, and integrating the minimizing interaction energy gives $F_1-F_0$. Hartree subtraction yields the exchange–correlation formula for symmetric density–density interactions with zero diagonal. At fixed external potential the energy at fractional particle number is the lower convex envelope of the sector ground energies, attained by mixing at most two sectors. | [Coupling integral](../DFT/Lattice/KohnSham/AdiabaticConnection.lean) · [Hartree subtraction](../DFT/Lattice/KohnSham/Hartree.lean) · [Fractional particle number](../DFT/Lattice/KohnSham/FractionalNumber.lean) |
| D3 ✅ | Fixed-$N$ ensembles and gauge-invariant quasi-free states of mean $N$ realize exactly the same one-body matrices. A quasi-free representative has sharp particle number $N$ exactly when the ensemble-representable matrix is idempotent. | [Representability theorems](../DFT/Lattice/RDMFT/QuasiFree.lean) · [Number fluctuations](../QM/ManyBody/QuasiFreeNumber.lean) |
| D10 | Free spinless fermions on unit tori. At any complete Fourier cutoff, the occupied Slater determinant minimizes energy and has constant density equal to the particle number. With r of g boundary modes occupied, the ground space has dimension C(g,r). | [Filled shells](../QM/ManyBody/Torus/FilledShell.lean) · [Partial fillings](../QM/ManyBody/Torus/OpenShell.lean) |
| E | E1–E2 unbounded spectral theorem and Stone, upstream in PhyslibAlpha · E3 Hardy, Kato–Rellich, Coulomb and molecular self-adjointness | `ForMathlib/Analysis/Hardy`, `QM/Schrodinger` |
| F | F3 ensemble-only densities: criteria and the triangle, four-site and cuboctahedron examples | `DFT/Lattice/Degeneracy`, blueprint `unified` |
| F5 | Unit ring with flux. A nearest-integer plane wave minimizes the kinetic energy. The energy has period one, and the two crossing modes have opposite currents. | [Ground energy and persistent current](../QM/ManyBody/Torus/Ring/Flux.lean) |
| G1 | For every finite-mode density matrix, the generalized one-body density matrix satisfies $0\leq\Gamma\leq I$. Its pairing block is antisymmetric and vanishes in number-conserving states. For a paired spinful orbital, the retarded Nambu Green matrix equals the BdG resolvent. | [Generalized density and pairing](../QM/ManyBody/Pairing.lean) · [Paired-orbital resolvent](../QM/Green/TwoMode/Nambu.lean) |
| G2 | In the fixed-number η-pair state with $m$ pairs on $L$ sites, the normalized staggered mode has occupation $m(L-m+1)/L$ in the on-site pair density matrix. In the full ordered-pair 2-RDM the normalized antisymmetric mode has twice this eigenvalue, giving $2\nu(1-\nu)$ per site at filling $m/L\to\nu$. | [η-pair theorem](../QM/ManyBody/EtaPairing.lean) |
| I3 | For a collinear lattice quasi-free state, exchange is the average of the two unpolarized exchange energies obtained by duplicating each spin block. This holds for fractional occupations and spin-independent pair interactions between distinct sites. | [Spin-scaling theorem](../DFT/Lattice/KohnSham/SpinScaling.lean) |

<a id="j4-complete"></a>

**J4 · Berry-phase polarization.** On a finite cyclic chain with nonzero neighboring overlap determinants, the
discrete Berry phase is frame independent and equals the sum of the Wannier-centre phases modulo 2π. For the
even SSH chain with distinct positive hoppings, it is zero when intracell hopping dominates and π when intercell
hopping dominates. [Frame independence](../QM/Finite/Topology/DiscreteBerryPhase.lean) · [Wannier centres](../QM/Finite/Topology/WannierCentre.lean) · [SSH chain](../QM/Finite/Topology/SSH.lean)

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
