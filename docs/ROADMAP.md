# Research roadmap

**Updated 2026-12-06.** The long-term aim is to follow an electronic-structure calculation all the way from a Hamiltonian to a density, a Kohn–Sham potential, and an energy or observable with a proved error bound. Three benchmark systems give that ambition a concrete meaning. For the asymmetric Hubbard dimer we should be able to check every quantity against the interacting solution. For a Coulomb molecule we should be able to prove binding and recover the nuclei from the density. For slowly varying matter we should be able to say how accurate a local approximation is.

🟡 means part of the stated result is proved. ⬜ means the target is open. Rows marked **new** are proposals for statement review. The [main results](MAIN_RESULTS.md) and [formalization log](formalization-log.md) record completed work.

<a id="next"></a>
<a id="2-priorities"></a>

## What to do next

| Order | Deliverable | Why start here |
|---|---|---|
| 1 | **K4 → N4.** The functional at zero site imbalance and a certified enclosure −0.416 ≤ F(5/4, 3/4) ≤ −0.4158 at t = 1, U = 4 are proved ([dimer functional](../DFT/Lattice/Bridge/HubbardDimer.lean) · [certificate](../DFT/Lattice/Bridge/HubbardDimerCertificate.lean)). Next derive the exact asymmetric functional (K4) and check the enclosure against it, then repeat the certificate in a finite basis. | This exercises the interacting Hamiltonian, constrained search, potential inversion and numerical certificate on the same example. [Dimer Hamiltonian](../QM/Green/HubbardDimer.lean) · [Dimer proposal](proposals/lattice-models-2026-12.md) |
| 2 | **E8.** Identify the one-body potential energy of an actual bound molecular state with the integral of the potential against its density. | The molecular ground-state theorem and the abstract Lieb theorem already exist. This is the first step that makes them speak about the same molecule. [Fermionic binding](../QM/Schrodinger/HVZ/FermionicBinding.lean) · [Lieb functional](../DFT/Continuum/General/Lieb.lean) |
| 3 | **F1.** At fixed positive screening, use the proved shell-overlap density to reduce the finite-momentum vertex integral to radial integrals. | This gives an independently checkable contribution to exchange before taking either limit. The self-energy contribution and the small-momentum remainder still need proofs. [Shell overlap](../QM/ManyBody/ShellOverlap.lean) · [Weak-screening theorem](../DFT/Continuum/HEG/ExchangeGradient/Yukawa.lean) |

**Ready for statement review.** the H4 identification of the reduced CI matrices and the Roothaan alternative in N1. **Keep F4 active** as the longer molecular problem. The first question there is which ground-state class admits a proof of positivity at a specified nucleus.

## 1. Molecules from their densities

<a id="track-e"></a>
<a id="track-m"></a>

| ID | Open result | First milestone and dependencies |
|---|---|---|
| **E8 ⬜ new** | Molecular Levy–Lieb theory in three dimensions. Identify the ensemble constrained search with the convex Lieb functional on the physical density space. | Start with the bound spinless fermionic sector. Prove the density pairing for Coulomb nuclear potentials on the molecular form domain and specialize the ground-density equality. The full result needs compactness at fixed density, lower semicontinuity and the pairing of densities in $L^1\cap L^3$ with potentials in $L^\infty+L^{3/2}$. [Molecular form](../QM/Schrodinger/HVZ/Form.lean) · [Hoffmann–Ostenhof](../DFT/Continuum/General/Weizsaecker.lean) · [Lieb (1983)](https://doi.org/10.1002/qua.560240302) |
| **E9 ⬜ new** | Exact three-dimensional Kohn–Sham inversion for two electrons in a spin singlet. | First take an explicit class of strictly positive, normalized orbitals u with controlled tails and Laplacian. For the density 2u², prove the ground-state transform for v = Δu/(2u), with kinetic operator −Δ/2, and uniqueness up to a constant. Then test the hypotheses on a Coulombic density, including behavior at its cusp. [Periodic inversion](../DFT/Continuum/Torus/GroundState/Inversion.lean) · [Hydrogen density](../QM/Schrodinger/Kato/HydrogenCusp.lean) |
| **F4 🟡** | Wilson reconstruction for molecular ground states. | Establish a pointwise density representative, its differentiability off the nuclei, the cusp, and strict positivity at each nucleus for a stated class of molecules. Almost-everywhere positivity cannot supply the value at a nucleus. Real analyticity away from the nuclei is a later target. [Exact hypotheses](../DFT/Continuum/Coulomb/Wilson.lean) · [Density cusp](../QM/Schrodinger/Kato/DensityCusp.lean) |
| **M5 ⬜ new** | A certified chemical bond. Start with the molecular ion H₂⁺. | Give an explicit normalized two-centre trial orbital at one separation. Include nuclear repulsion and prove its total energy lies strictly below the hydrogen-plus-proton threshold. Then prove the dissociation limit and existence of a minimizing separation for the clamped-nuclei energy curve. [Hydrogen atom](../QM/Schrodinger/Hydrogen.lean) · [Molecular Hamiltonian](../QM/Schrodinger/Molecular.lean) |
| **M6 ⬜ new** | London dispersion between neutral fragments. | In two finite, gapped fragments with simple ground states and zero permanent dipoles, couple the dipoles at order R⁻³. Derive the second-order coefficient −C₆/R⁶ and a strict-positivity criterion for C₆. For Coulomb atoms the additional work is localization, exclusion of lower ionic channels and a uniform remainder. [Extended-system benchmarks (M7)](#m7-dobson) · [Imaginary-frequency response](../QM/Finite/ImaginaryResponse.lean) · [Anapolitanos and Sigal](https://arxiv.org/abs/1205.4652) |

**Other open molecular work.** **M2 🟡** extends the real two-level conical-intersection theorem to higher-dimensional Hamiltonians. **M3 🟡** goes from finite-dimensional gapped branches to analytic perturbation and continuum molecular forces. **M4 ⬜** starts with a proof of the atomic virial theorem by dilation stationarity. **E3 ⬜** is the abstract Kato–Rellich lower bound. The proved operator results are candidates for Physlib. **E7 ⬜** covers Dirac–Coulomb self-adjointness and the order-1/c² Pauli reduction. [Molecular symmetry](proposals/molecules-2026-12.md) · [Coordinate scaling](../DFT/Continuum/General/CoordinateScaling.lean) · [Continuum operator plan](proposals/continuum-mean-field-2026-12.md)

## 2. From finite systems to bulk matter and approximate functionals

<a id="track-f"></a>

| ID | Open result | First milestone and dependencies |
|---|---|---|
| **F1 🟡** | Derive the screened exchange coefficient from the polarization integrals. | After the vertex reduction, combine vertex and self-energy terms at fixed screening. Bound the remainder before extracting the long-wavelength coefficient and taking the weak-screening limit. The existing 7/81 theorem starts at the explicit coefficient. [Yukawa coefficient](../DFT/Continuum/HEG/ExchangeGradient/Yukawa.lean) |
| **F2 🟡** | Carry density minimization through a lattice-to-continuum limit. | On the fixed unit ring, first prove convergence of the one-particle ground energy and density for a continuous potential under mesh refinement. Then seek a lower bound for convergent density sequences and a matching recovery sequence for the interacting functional. HK and KS limits require control of potentials. The thermodynamic limit also changes the volume. [Fixed-mode convergence](../QM/ManyBody/Torus/Ring/DiscreteKinetic.lean) · [Heat trace](../QM/ManyBody/Torus/Ring/HeatTraceLimit.lean) · [Periodic plan](proposals/periodic-2026-12.md) |
| **F6 ⬜ new** | Derive a local-density approximation with an error bound. | First combine neutral finite cells in a specified background and bound the interface energy by a term sublinear in total volume. Next establish the uniform-gas energy per volume for the chosen ensemble. The eventual target compares the grand-canonical Levy–Lieb energy, with the direct Hartree term separated, to the integral of that uniform-gas energy for a slowly varying density. [Localization kernels](../QM/ManyBody/Localization/Kernel.lean) · [Lewin, Lieb and Seiringer](https://arxiv.org/abs/1903.04046) |
| **F7 ⬜ new** | Strong-coupling DFT as optimal transport with Coulomb cost. | For two electrons at fixed density ρ of mass two, show that the pair probability of each admissible state is a transport plan with marginals ρ/2. This gives a lower bound for the scaled constrained search as the coupling grows. Start the converse with a smooth radial density. A recovery sequence must preserve its marginals and control kinetic cost and fermionic symmetry. [Coupling and scaling](../DFT/Continuum/General/CoordinateScaling.lean) · [Two-electron transport](https://arxiv.org/abs/1104.0603) |
| **F8 ⬜ new** | Put a functional used in electronic-structure codes under the same checks as the exact functional. Start with spin-unpolarized PBE exchange. | Prove the bounds on its enhancement factor for all reduced gradients. Then prove uniform coordinate scaling for the integrated functional on an explicit density class, defining the exchange integrand at vacuum. This gives a specification against which an implementation can be checked. [Exact scaling](../DFT/Continuum/General/CoordinateScaling.lean) · [Perdew, Burke and Ernzerhof](https://doi.org/10.1103/PhysRevLett.77.3865) |
| **E5 ⬜** | Stability of matter and continuum mean-field estimates. | Prove a fermionic Lieb–Thirring bound, develop Thomas–Fermi theory through Teller’s theorem, and prove a Lieb–Oxford bound on the indirect interaction. The last bound is also an input for the bulk program. [Continuum mean-field plan](proposals/continuum-mean-field-2026-12.md) |

<a id="m7-dobson"></a>

### M7 🟡 new · Dobson’s dispersion laws for extended systems

Take two parallel, nonoverlapping bodies at separation $D$, at zero temperature with nonretarded Coulomb coupling. Take the infinite-length or infinite-area limit before sending $D$ to infinity. The targets below give the leading interaction **energy** in the indicated normalization. Each $C>0$ depends on the system, and $b,D_0>0$ are microscopic length scales. The insulating and half-space benchmarks accompany the gapless response models in Table I of [Dobson, White and Rubio (2006)](https://doi.org/10.1103/PhysRevLett.96.073201).

| Geometry | Energy per | Target as $D\to\infty$ |
|---|---|---|
| Two insulating wires | length | $-C D^{-5}$ |
| Two metallic wires of fixed transverse size | length | $-C D^{-2}[\ln(D/b)]^{-3/2}$ |
| Two insulating sheets | area | $-C D^{-4}$ |
| Two metallic sheets with a long-wavelength 2D plasmon | area | $-C D^{-5/2}$ |
| Two neutral, undoped graphene sheets, in the random-phase approximation (RPA) | area | $-C D^{-3}$ |
| One metallic sheet and one neutral graphene sheet, in RPA | area | $-C D^{-3}\ln(D/D_0)$ |
| Two bulk half-spaces, [Lifshitz limit (M8)](#m8-lifshitz) | area | $-C D^{-2}$ |

**First proof target.** The geometric powers are proved: $\int dx\,(x^2+D^2)^{-3}=3\pi/(8D^5)$ and $\int d^2\rho\,(\rho^2+D^2)^{-3}=\pi/(2D^4)$ ([London kernel](../ForMathlib/Analysis/SpecialFunctions/LondonKernel.lean)). The resulting energies are $-\tfrac{3\pi}{8}C_6\lambda_1\lambda_2D^{-5}$ per length for wires and $-\tfrac{\pi}{2}C_6\sigma_1\sigma_2D^{-4}$ per area for sheets ([wires and sheets](../QM/Dispersion/London.lean)). Next tackle the metallic sheets: insert the coupled plasmon frequencies $\omega_\pm(q)=A\sqrt{q}\sqrt{1\pm e^{-qD}}$ in the zero-point energy shift, subtract the isolated-sheet energies, and rescale $u=qD$. The radial measure $q\,dq$ gives $D^{-5/2}$. Prove that the remaining integral is finite and strictly negative. To pass from this model to a sheet response, control the long-wavelength approximation under the integral. The wire calculation additionally needs uniform control of the logarithm from the intrawire Coulomb kernel. [Coupled-plasmon derivation](https://arxiv.org/abs/cond-mat/0507156)

**Graphene follow-up.** Derive the neutral-sheet law from the imaginary-frequency Dirac response. Then track the effect of a scale-dependent Fermi velocity: logarithmic velocity growth predicts an interaction proportional to $-D^{-3}/\ln(D/D_0)$ at large separation. State the velocity law as a hypothesis of that beyond-RPA result. [Dobson, Gould and Vignale (2014)](https://doi.org/10.1103/PhysRevX.4.021040)

<a id="m8-lifshitz"></a>

### M8 🟡 new · Lifshitz theory of macroscopic dispersion

For two planar, homogeneous, isotropic, nonmagnetic half-spaces separated by a vacuum gap $D$, derive the interaction free energy per area from their dielectric response on the imaginary-frequency axis. At temperature $T>0$ the target is
$$
\frac{\mathcal F(D,T)}{A}=\frac{k_BT}{2\pi}\sum_{n=0}^{\infty}{}'
\int_0^\infty q\,dq\sum_{p\in\{\mathrm{TE},\mathrm{TM}\}}
\log\!\left(1-r_{1p}r_{2p}e^{-2\kappa_nD}\right).
$$
Here $q$ is the in-plane wave number, $\xi_n=2\pi n k_BT/\hbar$, and $\kappa_n=\sqrt{q^2+\xi_n^2/c^2}$. The reflection amplitudes are evaluated at $(i\xi_n,q)$. The prime gives the static term half weight. [Dzyaloshinskii, Lifshitz and Pitaevskii](https://doi.org/10.1070/PU1961v004n02ABEH003330) · [Imaginary-frequency reflection formula](https://iopscience.iop.org/article/10.1088/1742-6596/161/1/012010)

1. **Start with the nonretarded dielectric limit.** The integral $\int_0^\infty q\log(1-ae^{-2qD})\,dq=-\operatorname{Li}_3(a)/(4D^2)$ for $0\le a<1$ is proved ([Lifshitz integral](../ForMathlib/Analysis/SpecialFunctions/Lifshitz.lean)). Use the product of the two electrostatic reflection coefficients for $a$. Under a summable dielectric contrast this gives the Hamaker law $\mathcal F/A=-A_H(T)/(12\pi D^2)$ and the coefficient behind the half-space row of M7. Its dilute limit should recover the integrated London interaction of M6.
2. **Restore retardation and temperature.** Derive the transverse electric and magnetic reflection amplitudes from the interface conditions. Control the Matsubara sum and its zero-temperature integral limit. Check the normalization against the ideal-mirror vacuum energy $E/A=-\pi^2\hbar c/(720D^3)$ at $T=0$. At positive temperature, isolate each polarization’s static term using the specified material response. [Matsubara machinery](../QM/Finite/Matsubara.lean)
3. **Prove a sign change.** Replace the vacuum by a dielectric fluid. With strict ordering $\epsilon_1(i\xi)<\epsilon_m(i\xi)<\epsilon_2(i\xi)$ across the contributing frequencies, prove repulsive pressure from the signs of the reflection products. For the graphene and metallic-sheet targets of M7, use the sheet’s wave-vector-dependent response in the reflection formula. [Dobson benchmarks](#m7-dobson) · [Three-medium theory](https://doi.org/10.1070/PU1961v004n02ABEH003330)

## 3. Exact benchmarks and calculations with error bounds

<a id="track-b"></a>
<a id="track-h"></a>
<a id="track-k"></a>
<a id="track-n"></a>

| ID | Open result | First milestone and dependencies |
|---|---|---|
| **K4 🟡** | Exact interacting and KS functionals of the asymmetric Hubbard dimer. | The ground energy and F(1, 1) = (U − √(U² + 16t²))/2 at zero imbalance are proved. Next, invert the site-density difference on the interior and evaluate the constrained search. Recover the exchange-correlation potential in a fixed gauge. [Lattice proposal](proposals/lattice-models-2026-12.md) · [Carrascal et al.](https://arxiv.org/abs/1502.02194) |
| **N4 🟡 new** | A calculation that returns a proof of its error bar. | The dimer enclosure −0.416 ≤ F(5/4, 3/4) ≤ −0.4158 at t = 1, U = 4 is proved, with width 0.0002. The upper bound uses convexity between two rational trial states and the lower bound an exact LDLᵀ certificate. Remaining: check it against the exact K4 functional and repeat in a finite basis. Original plan: at a prescribed dimer density, a feasible state gives an upper bound on the functional. A certified lower bound on E(v) gives the lower bound E(v) − v·ρ. Aim for rational endpoints within 0.01 hopping units at t = 1, U = 4 and site imbalance ½. Check the enclosure against K4, then repeat in a finite basis where the exact answer is unknown. A Temple bound needs an independent lower bound on the next distinct energy. [Lattice duality](../DFT/Lattice/KohnSham/Duality.lean) · [Residual bounds](../QM/Finite/Galerkin/Residual.lean) |
| **K7 🟡 new** | Lieb's flux-phase theorem: for a half-filled band on a planar graph with a mirror symmetry, the flux `π(ℓ − 2)/2` through each face of length `ℓ` cut by the mirror minimises the energy (E. H. Lieb, PRL 73, 2158 (1994)), for free electrons and for the Hubbard model. | Free electrons are proved. The trace-norm reflection inequality gives `2E([[A,B],[B,C]]) ≥ E([[A,B],[B,−A]]) + E([[−C,B],[B,C]])` for `B ≥ 0`, and π flux per plaquette is optimal on the two-leg ladder. Next: (a) the square lattice on a torus or cylinder with even sides, by iterating the reflections over all mirror lines of a minimiser, which needs compactness of the phase torus and control of the winding fluxes; (b) the Hubbard version, `U ≠ 0`, which needs fermionic reflection positivity on Fock space, with `LiebReflection` as a model. [FluxPhase](../QM/ManyBody/Lattice/FluxPhase.lean) · [ReflectionTraceNorm](../ForMathlib/Analysis/Matrix/ReflectionTraceNorm.lean) |
| **K8 ⬜ new** | The flux-phase conjecture: at half filling on a general planar bipartite graph, without reflection symmetry, the energy-minimising flux through every face of length `ℓ` is `π(ℓ − 2)/2` (π per square, 0 per hexagon). | Open research problem. A first target is a proof for small non-symmetric graphs, such as a single square with one extra pendant edge or two squares of unequal hoppings, by exact computation of `Tr |T|` as a function of the fluxes. Then look for an inequality that replaces reflection positivity. K7 supplies the definitions and the symmetric cases. Lieb–Loss, Duke Math. J. 71 (1993) |
| **N5 ⬜ new** | Green’s-function representability with noisy imaginary-frequency data. | For a fixed finite set of distinct poles, turn exact residue recovery into an explicit error bound using the inverse sampling matrix. Use the resulting intervals to reject one incompatible fit even after perturbing the samples. Pole separation and the sample grid enter the bound. [Sample uniqueness](../QM/Green/MatsubaraSamples.lean) · [Five-sample benchmark](../QM/Green/TwoMode/MatsubaraFit.lean) |

- **Wavefunctions.** **H4 🟡** needs the Fock-space identification of the reduced two-dimer CID counterexample. **H5 ⬜** is the MP2 energy formula and **H6 ⬜** the zero-temperature Kohn–Luttinger perturbation anomaly. [Wavefunction plan](proposals/wavefunction-methods-2026-12.md)
- **Lattice magnets.** **K3 🟡** needs the general-spin Marshall sign rule and Lieb–Mattis ordering. **K1 ✅** and **K2 ⬜** are Lieb’s half-filled Hubbard theorem and Nagaoka ferromagnetism. K1 is proved: Lieb's theorem for the half-filled repulsive Hubbard model (ground space of dimension `2S + 1`, `S = ||A| - |B||/2`, site-dependent `U` in the particle–hole symmetric form and constant `U` in Lieb's form; statements of [SPEC §7](../SPEC.md) approved 2026-12-09) ([Hubbard](../QM/ManyBody/Lattice/Hubbard.lean) · [LiebAttractive](../QM/ManyBody/Lattice/LiebAttractive.lean) · [HubbardParticleHole](../QM/ManyBody/Lattice/HubbardParticleHole.lean) · [LiebSpin](../QM/ManyBody/Lattice/LiebSpin.lean) · [Lieb](../QM/ManyBody/Lattice/Lieb.lean)). The flux-phase theorem and conjecture are K7 and K8 in the table above. [Lattice plan](proposals/lattice-models-2026-12.md)
- **Occupation spectra.** **B7 ⬜** is the generalized Pauli theorem for the remaining range N ≥ 3, 2N ≤ d, d ≥ 8. Necessity needs Schubert intersection theory. Sufficiency needs the relative moment polytope and branching multiplicities. [Reductions](proposals/pauli-constraints-2026-12.md)
- **Numerics.** **N1 🟡** needs the Roothaan convergence or two-cycle alternative under a uniform gap. **N3 ⬜** asks for basis-set error rates from nuclear cusps. These address iteration error and basis error separately in a future molecular certificate. [Numerical analysis plan](proposals/numerical-analysis-2026-12.md)

## 4. Response, quantum phases and additional density variables

<a id="track-g"></a>
<a id="track-l"></a>

| ID | Open result | First milestone and dependencies |
|---|---|---|
| **L5 ⬜ new** | Finite-temperature adiabatic-connection fluctuation–dissipation formula on a lattice. | Recover the equal-time connected density covariance from a bosonic Matsubara sum in a finite Gibbs state. Isolate the zero-frequency contribution from equal-energy transitions. A conserved observable with nonzero thermal variance is the first test. Then integrate along a fixed-density coupling path to obtain a correlation **free energy**. [Thermal spectrum](../QM/Finite/FluctuationDissipation.lean) · [Zero-temperature ACFD](../DFT/Lattice/KohnSham/ACFD.lean) · [Response plan](proposals/response-correlation-2026-12.md) |
| **L6 ⬜ new** | Exhibit a double excitation that an adiabatic TDDFT kernel cannot reproduce. | At one interacting asymmetric Hubbard-dimer parameter point, prove that the site-imbalance response has two distinct positive-frequency poles with nonzero residues. The KS response has one. Show algebraically that a frequency-independent scalar kernel can shift that pole but cannot produce the second. K4 supplies the density-matched KS reference. [Kubo response](../QM/Finite/Kubo.lean) · [Carrascal et al.](https://arxiv.org/abs/1802.09988) |
| **J5 ⬜ new** | Connect a computed lattice Chern number to the continuum band invariant. | For one smooth gapped two-band projector on the Brillouin torus, bound the plaquette phase error against the Berry-curvature flux uniformly under mesh refinement. Once the total error is below half a Chern unit, integrality gives exact agreement. [Finite-grid invariant](../QM/Finite/Topology/LatticeChern.lean) · [Band plan](proposals/bands-topology-2026-12.md) |
| **P1 ⬜ new** | Noncollinear spin DFT for mixed states. | Extend the sharp rank-one spin-density estimate to smooth finite mixtures, first with a uniform lower eigenvalue bound on the matrix density. Rank loss and passage to countable ensembles require a weak matrix square-root chain rule and lower semicontinuity. [Spin-density identity](../QM/Finite/SpinDensity.lean) · [Scalar estimate](../DFT/Continuum/General/Weizsaecker.lean) |
| **P2 ⬜ new** | Electron–photon DFT with a controlled photon cutoff. | Couple a finite electronic dimer to one oscillator mode, including dipole self-energy. At fixed cutoff, instantiate the scope with the site imbalance and oscillator displacement. For cutoff removal, first prove convergence of the ground energy from nested oscillator trial spaces and a form-core estimate. A continuum Pauli–Fierz Hamiltonian and unique continuation are longer-term goals. [Finite scopes](../DFT/Scope/Functionals.lean) · [Integrated QEDFT ingredients](formalization-log.md) |

**Other open response and phase problems.** **L3 🟡** needs the Hartree–Fock second-variation theorem behind Thouless stability. **G4 🟡** extends the prescribed-path leakage bound to coupled Born–Oppenheimer dynamics. **G5–G8 ⬜** cover the Migdal vertex estimate, the Eliashberg equations, the Mermin–Wagner theorem and Kohn–Luttinger pairing. [Casida eigenspaces](../QM/ManyBody/Response/RingRiccati.lean) · [Adiabatic bound](../QM/Finite/Adiabatic.lean) · [Superconductivity plan](proposals/superconductivity-2026-12.md)

## Working conventions

Miguel approves definitions and theorem statements in the blueprint before proof work begins. Keep one research-scale problem active alongside the shorter benchmarks. Record completed items in the log and remove them here. Retain shared proposals while they still cover open items. The regular review covers deduplication, upstream contributions to Mathlib and Physlib, and dependency checks on Physlib releases. [Contribution rules](AGENTS.md) · [Work locks](LOCKS.md) · [Build notes](../README.md#building)
