# Research roadmap

**Updated 2026-12-14.** The goal is to take an electronic Hamiltonian through to a density, a Kohn–Sham potential and an observable with a proved error bound. Three benchmarks guide the work: the asymmetric Hubbard dimer, a bound Coulomb molecule, and slowly varying matter with a controlled local approximation.

⬜ Open · 🟡 Partly proved · ✅ Completed. **Review** marks a proposed statement awaiting approval. The [main results](MAIN_RESULTS.md) list checked declarations, and the [formalization log](formalization-log.md) records completed milestones.

<a id="next"></a>
<a id="2-priorities"></a>

## What to do next

| Item | Next decision or calculation |
|---|---|
| N1 · Self-consistent field iteration | Prove analytic curve selection for the points minimizing the gradient norm on each nonzero energy level of the ambient polynomial. The transfer from such an arc to parity convergence is formalized. [Roothaan proof](../QM/ManyBody/SCF/Roothaan.lean) |
| F4 · Molecular density | Extend nuclear positivity to interacting ground states. The [one-electron spectral theorem](../DFT/Continuum/Coulomb/OneElectron.lean) covers arbitrary distinct clamped nuclei of positive charge. |

<a id="track-e"></a>
<a id="track-m"></a>

## 1. Molecules from their densities

| Item | Remaining milestone |
|---|---|
| F4 🟡 · Wilson reconstruction | ✅ Bound one-electron molecules satisfy all Wilson hypotheses, including positivity at every nucleus. Nuclear positivity for interacting molecular ground states remains open. [One-electron proof](../DFT/Continuum/Coulomb/OneElectron.lean) · [Wilson reconstruction](../DFT/Continuum/Coulomb/Wilson.lean) · [Density regularity](../QM/Schrodinger/Kato/Steiner.lean) |
| M5 ✅ · Binding in H₂⁺ | The continuous energy curve diverges at collision, tends to $-1/2$ hartree at dissociation, and attains its global minimum at a finite positive separation. Lean proves $E(2)<-0.5537$ hartree and $1<R<5$ bohr whenever $E(R)\le E(2)$, covering every global minimizer. At two bohr the certified trial energy, including nuclear repulsion, lies between −0.553772 and −0.553771 hartree. [Equilibrium proof](../QM/Schrodinger/HVZ/HydrogenIonCurve.lean) · [Two-centre lower bound](../QM/Schrodinger/HVZ/HydrogenIonBarta.lean) · [Binding proof](../QM/Schrodinger/HVZ/HydrogenIon.lean) · [Hamiltonian domain](../QM/Schrodinger/HVZ/HydrogenIonDomain.lean) · [Numerical check](../numerics/h2plus_binding.py) |
| M6 ✅ · London dispersion | For two neutral hydrogen atoms with clamped protons, the unrestricted energy including nuclear repulsion satisfies $E(R)=-1-C_6/R^6+o(R^{-6})$ uniformly in the internuclear axis. The spin-singlet sector has the same leading coefficient. The positive, axis-independent $C_6$ is the dipole matrix element of the independent hydrogen pair’s reduced resolvent. The rational trial gives $C_6\ge 6313807/971504$. The physical coefficient also has a certified rational upper bound, given below. [Uniform London law](../QM/Dispersion/Channels/UniformLondon.lean) · [Spin-singlet law](../QM/Dispersion/Channels/SingletLondon.lean) · [Matching bounds and numerical lower bound](../QM/Dispersion/Channels/ContinuumLondon.lean) · [Continuum response](../QM/Dispersion/Channels/ReducedResolvent.lean) · [Radial enclosure](../QM/Dispersion/RadialWeakForm.lean) · [Seventh-order trial bound](../QM/Dispersion/LondonRemainder.lean) · [Finite-fragment theorem](../QM/Dispersion/FiniteFragments.lean) |
| M6 ✅ · Sharper singlet benchmark | For every fixed unit axis, the singlet ground energy including nuclear repulsion satisfies $\lvert E(R)+1+C_6/R^6\rvert\le A/R^7$ for all $R\ge R_0$, with $A,R_0>0$. The physical coefficient satisfies $6.49<6313807/971504\le C_6\le16102466193941/2477527557792<6.50$. A smooth response correction supported inside $R/4$ has residual $O(R^{-1})$. The opposite assignment balls are disjoint, and the orbital tails control exchange at order $R^{-8}$. [Singlet energy theorem](../QM/Dispersion/Channels/Response/SingletRate.lean) · [Localized response](../QM/Dispersion/Channels/Response/Localization.lean) · [Exchange and parity estimates](../QM/Dispersion/Channels/Response/Parity.lean) · [Physical coefficient enclosure](../QM/Dispersion/Channels/LondonFluxWeak.lean) |
| M2 🟡 · Conical intersections | Extend the real two-level theorem to higher-dimensional Hamiltonians. [Molecular symmetry plan](proposals/molecules-2026-12.md) |
| M3 🟡 · Molecular forces | Extend the finite-dimensional gapped-branch result to analytic perturbation and continuum molecular forces. [Molecular symmetry plan](proposals/molecules-2026-12.md) |
| M4 ✅ · Atomic virial theorem | Every eigenstate of the closed interacting atomic Hamiltonian satisfies $2\langle T\rangle+\langle V\rangle=0$. The identity holds between any two eigenvectors of the same energy. For $N\ge1$ and $Z>N-1$ a normalized spinless fermionic ground state realizes $\langle T\rangle=-E$ and $\langle V\rangle=2E$. [Finite-dilation proof](../QM/Schrodinger/HVZ/Virial.lean) · [Molecular extension](proposals/molecules-2026-12.md) |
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
| K2 ✅ · Nagaoka ferromagnetism | In the one-hole projected Hubbard model with symmetric nonnegative hopping and connected positive bonds, the ground energy equals $\lambda_{\min}(-t)$ and a fully polarized ground state exists. Connectivity in every magnetization sector gives exactly one spin-$N/2$ multiplet of dimension $N+1$. The proof includes the fermionic sign and a sufficient hub connectivity criterion. [Lean proof](../QM/ManyBody/Lattice/Nagaoka.lean) · [Lattice plan](proposals/lattice-models-2026-12.md) |
| K3 ✅ · Bipartite spin systems | For uniform positive integer or half-integer spin on a finite connected bipartite graph with an edge and positive couplings, the sector ground vector is unique up to phase with strict Marshall signs. The ground spin is $S_0=s\bigl\lvert \lvert A\rvert-\lvert B\rvert\bigr\rvert$ and the lowest levels increase strictly for $S\ge S_0$. [General spin](../QM/ManyBody/Lattice/GeneralSpin.lean) · [Ordering](../QM/ManyBody/Lattice/LiebMattis.lean) |
| B7 ⬜ · Generalized Pauli constraints | Treat $N\ge3$, $2N\le d$, $d\ge8$. Necessity needs Schubert intersection theory and sufficiency needs the relative moment polytope and branching multiplicities. [Reductions](proposals/pauli-constraints-2026-12.md) |

<a id="track-g"></a>
<a id="track-l"></a>

## 4. Response, quantum phases and additional density variables

| Item | Remaining milestone |
|---|---|
| L5 ✅ · Thermal lattice ACFD | For a fixed-density Gibbs path, the correlation free energy is nonpositive and equals the coupling integral of the change in weighted Matsubara sums. Equal-energy transitions contribute at zero frequency. [Bosonic inversion](../QM/Finite/BosonicSum.lean) · [Thermal ACFD](../DFT/Lattice/KohnSham/ThermalACFD.lean) |
| L3 ✅ · Thouless stability | At a stationary real Hartree–Fock projector, second-order stability is equivalent to nonnegativity of both particle-hole forms $A+B$ and $A-B$. A four-orbital counterexample rules out the proposed converse from semidefiniteness to local minimality. [Thouless proof](../QM/ManyBody/Response/Thouless.lean) · [Casida eigenspaces](../QM/ManyBody/Response/RingRiccati.lean) |
| G4 ✅ · Born–Oppenheimer dynamics | On a fixed finite nuclear lattice, the effective band Hamiltonian includes the electronic overlaps. Under nonresonance on coupled transitions, the wave-packet error is at most $C/M$ for all physical times $0\le t\le M$ at mass $M$. [Coupled dynamics](../QM/Finite/BornOppenheimer.lean) · [Prescribed paths](../QM/Finite/Adiabatic.lean) |
| G5 ⬜ · Superconductivity | Bound the first Migdal vertex correction. [Individual statements](proposals/superconductivity-2026-12.md) |
| G7 ✅ · Mermin–Wagner | At positive temperature, finite-range isotropic quantum spins on finite subsets of the square lattice, including chains, have vanishing spontaneous magnetization. The bound is uniform in volume and site. [Bogoliubov inequality](../QM/Finite/Bogoliubov.lean) · [Spin rotations](../QM/ManyBody/Lattice/SpinRotation.lean) · [Thermodynamic limsup](../QM/ManyBody/Lattice/MerminWagner.lean) |
| G7b ✅ · Peierls ordering | In the zero-field nearest-neighbor square-lattice Ising ferromagnet with plus exterior, $4\beta J\ge\log 15$ implies local magnetization at least $1/2$ uniformly in box size and in the thermodynamic liminf. [Contour proof](../QM/ManyBody/Lattice/Ising.lean) |
| G7c ✅ · Weak XXZ anisotropy | At fixed positive temperature, the squared local moment is bounded by an explicit inverse logarithm of the reciprocal field and anisotropy scale. The bound passes to the thermodynamic and zero-field upper limits. [Quantitative bound](../QM/ManyBody/Lattice/XXZ.lean) |
| G7d ✅ · Pinned XXZ gap | In square boxes with fixed plus exterior, the spin-half easy-axis model with unit exchange has a unique all-plus ground state and gap at least $2\Delta$ for $\Delta>0$. [Wall energy and gap](../QM/ManyBody/Lattice/XXZGap.lean) |
| G7e–G7f ✅ · Strong easy-axis bound | For $1+\Delta\ge100000$, $\beta(1+\Delta)\ge\log 15+1/3$ suffices for $\langle S^z_p\rangle\ge1/4$ at every site and volume. This gives a lower sufficient inverse temperature than the general bound below. [Heat traces](../QM/Finite/HeatTrace.lean) · [Proof](../QM/ManyBody/Lattice/XXZThermal.lean) |
| G7g ✅ · Order for every easy axis | For every $\Delta>0$ the zero-field pinned spin-half XXZ model has $\langle S^z_p\rangle\ge 1/4$ at every site and in the thermodynamic liminf for all $\beta\ge\beta_*(\Delta,1/4)$. The saturation error is at most $A(\Delta)e^{-\beta\Delta/16}$ at sufficiently low temperature, uniformly in volume. [Exact supports](../QM/ManyBody/Lattice/Order/Peierls.lean) · [Minimum slices](../QM/ManyBody/Lattice/Order/Estimate.lean) · [Summation](../QM/ManyBody/Lattice/Order/Sum.lean) · [Threshold and order](../QM/ManyBody/Lattice/Order/EasyAxis.lean) |
| G7h ✅ · Free-boundary spontaneous magnetization | For every $\Delta>0$ and $\beta\ge\beta_*(\Delta,1/4)$ the mean longitudinal spin per site obeys $\liminf_{h\downarrow0}\liminf_{N\to\infty}m_N(h)\ge1/4$ without exterior pins. The sharper strong-axis threshold also applies. [Surface comparison and limits](../QM/ManyBody/Lattice/Order/Free.lean) |
| G7i 🟡 · Weak-axis ordering scale | For $0<\Delta\le1$ the inverse temperature for a quarter spin satisfies $\log(1/(18\Delta))/918\le\beta_{1/4}\le(45+(128/63)\log(1/\Delta))/\Delta$. The target of a single logarithm remains open. [Spin representation](../QM/ManyBody/Lattice/Order/Identification.lean) · [Necessary condition](../QM/ManyBody/Lattice/Order/Weak.lean) · [Threshold](../QM/ManyBody/Lattice/Order/Scale.lean) · [Sharper upper bound](../QM/ManyBody/Lattice/Order/Grouped/Threshold.lean) |
| G7i.14 ✅ · Exact activation energy | For $0<\Delta\le1$ the spontaneous magnetization deficit satisfies $-\log(1/2-m_*)=2\beta\Delta+O(\log\beta)$ uniformly as $\beta\to\infty$. The activation energy is $2\Delta$ at fixed anisotropy. [Zero-field criterion](../QM/ManyBody/Lattice/Order/Blocks/Criterion.lean) · [Upper bound](../QM/ManyBody/Lattice/Order/Blocks/Thermal.lean) · [Lower bound](../QM/ManyBody/Lattice/Order/Blocks/Gas.lean) · [Limits](../QM/ManyBody/Lattice/Order/Blocks/Activation.lean) |
| G7f.1–G7f.9 ✅ · Domain walls | Wall density, equal-time contours, local fluctuations and repeated direction blocks have separate quantitative estimates. [Bounds and hypotheses](formalization-log.md#xxz-wall-estimates) |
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
