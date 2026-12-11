# Research roadmap

**Updated 2026-12-11.** The goal is to take an electronic Hamiltonian through to a density, a Kohn–Sham potential and an observable with a proved error bound. Three benchmarks guide the work: the asymmetric Hubbard dimer, a bound Coulomb molecule, and slowly varying matter with a controlled local approximation.

⬜ Open · 🟡 Partly proved · ✅ Completed. **Review** marks a proposed statement awaiting approval. The [main results](MAIN_RESULTS.md) list checked declarations, and the [formalization log](formalization-log.md) records completed milestones.

<a id="next"></a>
<a id="2-priorities"></a>

## What to do next

| Item | Next decision or calculation |
|---|---|
| N1 · Self-consistent field iteration | Prove analytic curve selection for the points minimizing the gradient norm on each nonzero energy level of the ambient polynomial. The transfer from such an arc to parity convergence is formalized. [Roothaan proof](../QM/ManyBody/SCF/Roothaan.lean) |
| F4 · Molecular density | Identify a class of ground states for which the density is strictly positive at each nucleus. This is the longer molecular problem. [Wilson hypotheses](../DFT/Continuum/Coulomb/Wilson.lean) |

<a id="track-e"></a>
<a id="track-m"></a>

## 1. Molecules from their densities

| Item | Remaining milestone |
|---|---|
| F4 🟡 · Wilson reconstruction | Construct a pointwise ground-state density with the nuclear cusp, positivity at each nucleus and differentiability away from the nuclei. Analyticity away from the nuclei is a later target. [Wilson theorem](../DFT/Continuum/Coulomb/Wilson.lean) · [Density cusp](../QM/Schrodinger/Kato/DensityCusp.lean) |
| M5 🟡 · Binding in H₂⁺ | Prove the dissociation limit and existence of a minimizing separation. At two bohr the certified trial energy, including nuclear repulsion, lies between −0.553772 and −0.553771 hartree. [Binding proof](../QM/Schrodinger/HVZ/HydrogenIon.lean) · [Hamiltonian domain](../QM/Schrodinger/HVZ/HydrogenIonDomain.lean) · [Numerical check](../numerics/h2plus_binding.py) |
| M6 🟡 · London dispersion | ✅ For two finite gapped fragments with zero permanent dipoles, the scaled energy shift tends to the negative London coefficient. Strict attraction requires a nonzero dipole-coupled transition. The Coulomb-atom extension still needs localization, control of ionic channels and a uniform remainder. [Finite-fragment proof](../QM/Dispersion/FiniteFragments.lean) · [Imaginary-frequency response](../QM/Finite/ImaginaryResponse.lean) · [Coulomb analysis](https://arxiv.org/abs/1205.4652) |
| M2 🟡 · Conical intersections | Extend the real two-level theorem to higher-dimensional Hamiltonians. [Molecular symmetry plan](proposals/molecules-2026-12.md) |
| M3 🟡 · Molecular forces | Extend the finite-dimensional gapped-branch result to analytic perturbation and continuum molecular forces. [Molecular symmetry plan](proposals/molecules-2026-12.md) |
| M4 ⬜ · Atomic virial theorem | Derive the virial identity from stationarity under dilations. [Molecular plan](proposals/molecules-2026-12.md) · [Coordinate scaling](../DFT/Continuum/General/CoordinateScaling.lean) |
| E7 ⬜ · Relativistic Hamiltonians | Establish Dirac–Coulomb self-adjointness and the Pauli reduction through order $1/c^2$. [Continuum operator plan](proposals/continuum-mean-field-2026-12.md) |
| E9 ⬜ · Two-electron Kohn–Sham inversion · **Review** | For positive normalized $u$ with controlled tails and Laplacian, prove the ground-state transform for density $2u^2$ and potential $\Delta u/(2u)$, with uniqueness up to a constant. Then treat a Coulomb cusp. [Periodic inversion](../DFT/Continuum/Torus/GroundState/Inversion.lean) · [Hydrogen density](../QM/Schrodinger/Kato/HydrogenCusp.lean) |

<a id="track-f"></a>

## 2. From finite systems to bulk matter and approximate functionals

| Item | Remaining milestone |
|---|---|
| F2 🟡 · Lattice-to-continuum limit | Prove convergence of the one-particle ground energy and density for a continuous potential under mesh refinement on a fixed ring. For the interacting functional, establish a lower bound and a matching recovery sequence. [Discrete kinetic energy](../QM/ManyBody/Torus/Ring/DiscreteKinetic.lean) · [Heat trace](../QM/ManyBody/Torus/Ring/HeatTraceLimit.lean) · [Periodic plan](proposals/periodic-2026-12.md) |
| E5 ⬜ · Stability and mean-field bounds | Prove a fermionic Lieb–Thirring bound, Thomas–Fermi theory through Teller’s theorem, and a Lieb–Oxford bound on the indirect interaction. [Continuum mean-field plan](proposals/continuum-mean-field-2026-12.md) |
| F6 ⬜ · Local-density error bound · **Review** | Bound the interface energy of neutral cells by a sublinear function of volume. Use the resulting uniform-gas energy per volume for a slowly varying density, treating the direct Hartree term separately. [Localization kernels](../QM/ManyBody/Localization/Kernel.lean) · [Lewin, Lieb and Seiringer](https://arxiv.org/abs/1903.04046) |
| F7 ⬜ · Strong-coupling optimal transport · **Review** | For two electrons of density $\rho$, use the pair distribution with marginals $\rho/2$ to bound the scaled constrained search below. Construct a recovery sequence first for a smooth radial density, controlling its marginals, kinetic cost and fermionic symmetry. [Scaling](../DFT/Continuum/General/CoordinateScaling.lean) · [Two-electron transport](https://arxiv.org/abs/1104.0603) |

<a id="track-b"></a>
<a id="track-h"></a>
<a id="track-k"></a>
<a id="track-n"></a>

## 3. Exact benchmarks and calculations with error bounds

| Item | Remaining milestone |
|---|---|
| N1 🟡 · SCF convergence | Optimal damping is proved. For undamped iteration the gap gives quantitative descent, summable squared two-step distances, and both spectral updates at every accumulation pair with the original gap. Convergence of the even and odd iterates now reduces to analytic curve selection for a real polynomial. [Numerical analysis plan](proposals/numerical-analysis-2026-12.md) |
| N3 ⬜ · Basis-set error | Derive basis-set convergence rates from nuclear cusps. [Numerical analysis plan](proposals/numerical-analysis-2026-12.md) |
| K2 ⬜ · Nagaoka ferromagnetism | Establish saturated ferromagnetism with one hole in the projected infinite-repulsion Hubbard model. [Lattice plan](proposals/lattice-models-2026-12.md) |
| K3 🟡 · Bipartite spin systems | Extend the Marshall sign rule to general spin and prove Lieb–Mattis ordering. [Lattice plan](proposals/lattice-models-2026-12.md) |
| B7 ⬜ · Generalized Pauli constraints | Treat $N\ge3$, $2N\le d$, $d\ge8$. Necessity needs Schubert intersection theory and sufficiency needs the relative moment polytope and branching multiplicities. [Reductions](proposals/pauli-constraints-2026-12.md) |

<a id="track-g"></a>
<a id="track-l"></a>

## 4. Response, quantum phases and additional density variables

| Item | Remaining milestone |
|---|---|
| L5 🟡 · Thermal lattice ACFD | Recover covariance for general density observables, including equal-energy transitions. Then integrate along a fixed-density coupling path to obtain the correlation free energy. [Conserved mode](../QM/Finite/BosonicCovariance.lean) · [Thermal spectrum](../QM/Finite/FluctuationDissipation.lean) · [Zero-temperature ACFD](../DFT/Lattice/KohnSham/ACFD.lean) |
| L3 🟡 · Thouless stability | Prove the Hartree–Fock second-variation theorem. [Casida eigenspaces](../QM/ManyBody/Response/RingRiccati.lean) · [Response plan](proposals/response-correlation-2026-12.md) |
| G4 🟡 · Born–Oppenheimer dynamics | Extend the prescribed-path leakage bound to coupled dynamics. [Adiabatic bound](../QM/Finite/Adiabatic.lean) |
| G5, G7 ⬜ · Superconductivity and magnetic order | G5 bounds the first Migdal vertex correction. G7 starts the Mermin–Wagner proof with a finite-volume Bogoliubov inequality. [Individual statements](proposals/superconductivity-2026-12.md) |
| J5 ⬜ · Lattice Chern number · **Review** | For a smooth gapped two-band projector, bound the plaquette phase error against the Berry-curvature flux. An error below half a Chern unit forces the two integers to agree. [Finite-grid invariant](../QM/Finite/Topology/LatticeChern.lean) · [Band plan](proposals/bands-topology-2026-12.md) |
| P1 ⬜ · Noncollinear spin DFT · **Review** | Extend the rank-one spin-density estimate to smooth finite mixtures with a uniform lower eigenvalue bound. Rank loss and countable ensembles require a weak square-root chain rule and lower semicontinuity. [Spin-density identity](../QM/Finite/SpinDensity.lean) · [Scalar estimate](../DFT/Continuum/General/Weizsaecker.lean) |

## Completed benchmarks

| Area | Checked results |
|---|---|
| Molecules and functionals | E3, [Kato–Rellich lower bound](../QM/Schrodinger/KatoRellichLowerBound.lean). E8, [ensemble attainment](../DFT/Continuum/Coulomb/EnsembleEpigraph.lean) and [Lieb duality](../DFT/Continuum/Coulomb/LiebDuality.lean). F1, [screened exchange coefficient](../DFT/Continuum/HEG/ExchangeGradient/ScreenedResponse.lean). F8, [PBE exchange bounds and scaling](../DFT/Continuum/General/PBEExchange.lean). |
| Wavefunctions | H4, [CID size-consistency gap](../QM/ManyBody/Wavefunction/TwoDimerCID.lean). H5, [canonical MP2](../QM/ManyBody/Wavefunction/MP2.lean). H6, [thermal and ground-state agreement](../QM/Finite/ThermalGroundAgreement.lean). [Wavefunction plan](proposals/wavefunction-methods-2026-12.md) |
| Lattice models | K1, [Lieb’s half-filled Hubbard theorem](../QM/ManyBody/Lattice/Lieb.lean). K4, [exact dimer XC](../DFT/Lattice/Bridge/HubbardDimerXC.lean). K7, [mirror flux minima](../QM/ManyBody/Lattice/FluxPhaseHubbardMinimum.lean). K8, [flux on trees of rings](proposals/flux-phase-k8.md). L6, [double excitation in the dimer](../DFT/Lattice/Bridge/HubbardDimerResponse.lean). |
| Superconductivity | G6 ✅ · Finite Matsubara Eliashberg equations. The normal branch, the derivative of the pairing map and the eigenvalue-one criterion are proved for an Einstein phonon. [Lean proof](../QM/Green/Superconductivity/Eliashberg.lean) |
| Superconductivity | G8 ✅ · Kohn–Luttinger attraction. For a spherical Fermi sea with repulsive contact coupling, the second-order crossed particle–hole diagram gives a strictly negative p-wave coefficient. [Exact coefficient](../DFT/Continuum/HEG/KohnLuttinger.lean) |
| Electron–photon DFT | P2 ✅ · For the one-electron, two-site dimer with dipole self-energy, the ground energy is a constrained search over site imbalance and oscillator displacement. Finite-photon energies decrease to the full form-domain energy for every hopping, coupling and pair of fields. [Density search and cutoff proof](../DFT/Scope/PhotonDimer.lean) |
| Numerical certificates | N4, [three-site Lieb-functional enclosure](../DFT/Lattice/Bridge/HubbardTrimerCertificate.lean). N5, [fixed-pole residue bounds with noisy data](../QM/Green/MatsubaraSamples.lean). |

<a id="m7-dobson"></a>
<a id="m8-lifshitz"></a>

The completed dispersion benchmarks include the energy laws for [wires, sheets and graphene (M7)](dispersion-benchmarks.md#m7-dobson) and [Lifshitz theory for half-spaces (M8)](dispersion-benchmarks.md#m8-lifshitz). The benchmark notes give model assumptions, coefficients, proof links and numerical checks.

## Working conventions

Miguel approves definitions and theorem statements in the blueprint before proof work begins. Keep one research-scale problem active alongside shorter benchmarks. Record completed work in the formalization log and retain shared proposals while they cover open items. Review upstream candidates and dependencies when Physlib releases change. [Contribution rules](AGENTS.md) · [Work locks](LOCKS.md) · [Build notes](../README.md#building)
