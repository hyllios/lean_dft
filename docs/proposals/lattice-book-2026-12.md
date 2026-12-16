# The Mathematics of Density Functional Theory and Related Approaches on a Lattice

[Research roadmap](../ROADMAP.md#lattice-book) · [Lean results](../MAIN_RESULTS.md) · [Blueprint sources](../../blueprint/src/chapters/) · [Lessons from the proofs](../SURPRISES.md)

**Book and research plan · 16 December 2026.** A student who knows ordinary quantum mechanics and linear algebra should be able to follow the argument with pencil and paper. Start with two sites and one question. If I give you the charge on each site, what can you tell me about the Hamiltonian?

Each chapter starts from linked work in the repository. **A** gives a first calculation or theorem to develop. **B** asks how far it goes, often by changing just one assumption. These are proposals for the book. Some call for a new proof, others for a derivation connecting existing proofs. Open questions refer to this project and carry no claim of novelty. Retain the original roadmap IDs wherever a target already has one.

[I. Foundations](#foundations) · [II. Ground states and ensemble DFT](#ground) · [III. More variables](#variables) · [IV. Broken symmetry](#broken) · [V. TDDFT, double excitations and transport](#dynamics) · [VI. Related approaches](#related) · [Examples and proof guide](#guide)

Two routes across the book are [ensemble DFT](#lb11) → [double excitations](#lb24) and [superconducting DFT](#lb18) → [Griffin's Bose theory](#lb19) → [the hard-core pair model](#lb20).

<a id="outstanding"></a>

## What still needs to be done for the book?

**All 33 chapters have first drafts.** [Open the manuscript](../../book/lattice-dft.pdf) or use the chapter links below to jump to a calculation. The [chapter summaries](../../book/README.md) include a figure list. The [annotated references](../../book/chapters/notes.tex) suggest what to look for in each paper. The [guide](../../book/chapters/guide.tex) works through a Lean statement from ensemble DFT.

Chapter numbers give the reading order. The LB codes stay fixed so that existing links and the formalization log still refer to the same topics.

Each part has a calculation a reader can try on paper. The last column lists points to check during revision and research questions that remain open.

| Part | Calculation to follow | Review and open questions |
|---|---|---|
| [1–5 · Foundations](#foundations) | Use two sites to introduce amplitudes and reduced matrices. Use six sites to distinguish a physical pair matrix from one that passes the pair tests. | Check the normalization of each new density against the conventions of Chapters 1–5. |
| [6–13 · Ground states and ensembles](#ground) | Draw the possible fields for one density on the square. Follow charge transfer, excitations and self-consistency on the dimer. | Extend the triangle comparison to a density requiring a mixture even for complex states. |
| [14–17 · Additional variables](#variables) | Compare what spin, current, temperature and an oscillator reveal when the charge stays the same. | Chapter 17 separates the full oscillator ground-state results from the excitation spectrum at the first cutoff. |
| [18–21 · Broken symmetry](#broken) | Build the [comparison of three references](#lb20) with a smallest counterexample for each failure. | Decide when several pairing channels require fields between sites. Explain which locality assumptions would let a weak source reveal order. The [parked Bose questions](../ROADMAP.md#bose-dft) can close the discussion. |
| [22–26 · Dynamics](#dynamics) | Follow the dark singlet from an ensemble energy to a pulse experiment. Contrast ordinary and geometric evolution on the same initial state. | Check the distinction between an instantaneous field and a path through a singular square. Chapter 26 reconstructs loop currents from extra measurements. Memory in several charge channels remains open. |
| [27–33 · Related theories and limits](#related) | Compare states with identical charge using natural occupations, spin, addition spectra and embedded fragments. End with a stretched bond. | Distinguish the calculated barrier of two atomic tails from the [open question for the exact molecule](../ROADMAP.md#ks-dissociation). Separate growing a sample from refining a mesh. |

**During revision,** check that each repeated example uses consistent signs, units and normalization. Keep the assumptions of the limiting arguments beside the calculations they justify.

<a id="foundations"></a>

## I. From a Hamiltonian to a density

<a id="lb01"></a>

### 1 · Two sites and one electron (LB01)

[First draft](../../book/chapters/one.tex) · [PDF](../../book/lattice-dft.pdf#page=16). Start with the [one-particle problem](../../DFT/Lattice/Basic/SingleParticle.lean) and [ground-state variation](../../QM/Finite/GroundState.lean).

- **A.** Diagonalize the biased dimer, plot its ground energy against the bias, differentiate to obtain the charge imbalance and invert the curve. Account for the additive constant.
- **B.** [Send the hopping to zero](../formalization-log.md#iteration). Track the rounding of the level crossing, the susceptibility and the set of minimizing densities at zero bias. Use this example to introduce one-sided derivatives.

<a id="lb02"></a>

### 2 · Many particles on a graph (LB02)

[First draft](../../book/chapters/two.tex) · [PDF](../../book/lattice-dft.pdf#page=29). Use the [configuration basis](../../QM/ManyBody/Configurations.lean), [Fock space](../../QM/ManyBody/Fock.lean) and [change of representation](../../DFT/Lattice/Fermions/FockBridge.lean).

- **A.** Construct the two-electron Hubbard dimer in first and second quantization. Match occupation operators, hopping signs, spin sectors and degeneracies entry by entry.
- **B.** Compare spinless fermions and hard-core bosons on a chain. Close it into a ring and derive the particle-number-dependent boundary sign. Derive the [unique compensating twist](../formalization-log.md#chain-twist) in each partially filled sector.

<a id="lb03"></a>

### 3 · What survives taking a partial trace? (LB03)

[First draft](../../book/chapters/three.tex) · [PDF](../../book/lattice-dft.pdf#page=46). Begin with [one-body matrices](../../QM/ManyBody/RDM.lean), [two-body matrices](../../QM/ManyBody/RDM2.lean) and [Schmidt decomposition](../../QM/Finite/Schmidt.lean).

- **A.** Fix normalization conventions by deriving the trace, contraction, Pauli bounds and energy formula on the same dimer state. Follow the loss of information from a wavefunction to a site density.
- **B.** Find states with identical one-body matrices and different double occupations. Derive the [full intervals](../formalization-log.md#double-occupation) of interaction energies compatible with a specified complex one-body matrix for pure and mixed dimer singlets.

<a id="lb33"></a>

### 4 · The two-particle density matrix (LB33)

[First draft](../../book/chapters/four.tex) · [PDF](../../book/lattice-dft.pdf#page=59). The chapter starts with the cost of putting three fermions in two groups of three sites.

- **A.** Condition on detecting one particle. Derive the exchange hole from [Wick’s theorem](../../QM/ManyBody/QuasiFree.lean). Compare the cumulant and the correlation hole. Minimize the energy over pair matrices and derive the [P, Q and G conditions](../../QM/ManyBody/RDM2.lean).
- **B.** [Remove one condition at a time](../../QM/ManyBody/PairDensity/Separate.lean). The minimum rises from zero with P and Q to 3/4 with G. [Two diagonal T1 tests](../../QM/ManyBody/PairDensity/Six.lean) recover the physical energy of one. The diagonal T2 tests on distinct modes miss the same example. Use the integer group populations to explain the gap.

<a id="lb04"></a>

### 5 · Convexity for physicists (LB04)

[First draft](../../book/chapters/five.tex) · [PDF](../../book/lattice-dft.pdf#page=69). The chapter follows the [population staircase](../../QM/ManyBody/PairDensity/Tilt.lean) and the [dimer ellipse, gauge directions and exact two-spin supporting field](../../DFT/Scope/Geometry.lean). Introduce the [general finite-dimensional framework](../../DFT/Scope/Basic.lean) through [duality](../../DFT/Scope/Duality.lean) and [ranges of commuting observables](../../DFT/Scope/Abelian.lean).

- **A.** Draw the attainable density–energy pairs of the dimer. Obtain the ensemble functional by mixing states, the ground energy by tilting a line and the inverse potential from a supporting slope.
- **B.** Replace commuting occupations by two spin components. Compare pure and mixed expectation sets. Identify all linear combinations of observables acting as constants before taking a dual or an inverse.

<a id="ground"></a>

## II. Ground states, ensemble DFT and Kohn–Sham theory

<a id="lb05"></a>

### 6 · Hohenberg–Kohn and its exceptions (LB05)

[First draft](../../book/chapters/six.tex) · [PDF](../../book/lattice-dft.pdf#page=83). The chapter includes the [proof for varying hopping amplitudes](../../DFT/Lattice/Bridge/SquareUniqueness.lean). Read the [shared-state argument](../../DFT/Lattice/HK/Basic.lean), [square example](../../DFT/Lattice/HK/Examples.lean) and [generic theorem](../../DFT/Lattice/GenericHK/Main.lean) together.

- **A.** Derive the space of fields constant on the occupied configurations of a state. On the square, intersect this space with the inequalities that keep the state at the bottom of the spectrum. Mark both endpoints and their degeneracies.
- **B.** Explain the successive roles of connectivity, signs, ground-state support and genericity. Compare exceptional sets in potential space and density space. Track what can survive a small change of hopping.

<a id="lb06"></a>

### 7 · Which densities exist? (LB06)

[First draft](../../book/chapters/seven.tex) · [PDF](../../book/lattice-dft.pdf#page=99). The chapter starts with the [square crossing](../../DFT/Lattice/Bridge/SquareCooling/Endpoint.lean). It gives a field spread bound and closes with the test for an empty or full site. See the [occupation polytope](../../DFT/Lattice/KohnSham/Hypersimplex.lean), [triangle](../../DFT/Lattice/Degeneracy/Triangle.lean), [four-site model](../../DFT/Lattice/Degeneracy/FourSites.lean) and [cuboctahedron](../../DFT/Lattice/Degeneracy/Cuboctahedron.lean).

- **A.** Build a table for each example separating state representability, pure and ensemble ground-state representability, and uniqueness of the field. Repeat with real and complex amplitudes.
- **B.** Approach an empty or full site along interior densities. Use the [finite penalty criterion](../formalization-log.md#pinning) to contrast the divergent chain field with an empty site protected by interference.

<a id="lb07"></a>

### 8 · Levy search, Lieb duality and degeneracy (LB07)

[First draft](../../book/chapters/eight.tex) · [PDF](../../book/lattice-dft.pdf#page=115). The chapter gives both minima and all supporting fields along a [line of triangle densities](../../DFT/Lattice/Degeneracy/TriangleSearch.lean). It closes with [two unequal attractive dimers](../../DFT/Lattice/Bridge/Fractional/OddTotal.lean) where changing the number constraint reverses the preferred direction of transfer.

Start from [constrained search](../../DFT/Scope/Functionals.lean), [ground-space geometry](../../DFT/Scope/Degeneracy.lean) and [lattice duality](../../DFT/Lattice/KohnSham/Duality.lean).

- **A.** Compute the pure search and its lower convex envelope along a line crossing an ensemble-only region. Display the minimizing states and all supporting potentials along that line.
- **B.** [Compare separate charges, a shared total mean and a sharp total](../formalization-log.md#fragment-transfer) for two disconnected fragments. Determine where charge transfer produces a flat segment or a corner. Relate its slopes to fragment addition and removal energies.

<a id="lb08"></a>

### 9 · Existence and inversion of the KS system (LB08)

[First draft](../../book/chapters/nine.tex) · [PDF](../../book/lattice-dft.pdf#page=130). The chapter connects orbital filling on the cuboctahedron to the two inversions of an asymmetric Hubbard dimer. The [exact bias interval](../../DFT/Lattice/Bridge/DimerLimit/Selection.lean) propagates the uncertainty in a measured occupation. The [dissociation limit](../../DFT/Lattice/Bridge/DimerLimit/Plateau.lean) explains why the interacting bias can remain uncertain even as this error tends to zero.

Combine [ensemble existence](../../DFT/Lattice/KohnSham/Existence.lean), [Aufbau filling](../../DFT/Lattice/KohnSham/Aufbau.lean), [local inversion](../../DFT/Lattice/KohnSham/LocalInverse.lean) and the [asymmetric dimer](../../DFT/Lattice/Bridge/HubbardDimerAsymmetric.lean).

- **A.** [Solve the interacting and auxiliary dimer inversions at the same density](../formalization-log.md#density-resolution). Extract the effective potential, the individual kinetic energies and the double occupation. State when fractional occupations are needed.
- **B.** [Follow the static response at dissociation](../formalization-log.md#density-resolution) or near a shared ground state. Translate it into the error in a potential reconstructed from an inaccurate density. Compare with the [invisible-field criterion](../../DFT/Lattice/KohnSham/InvisibleFields.lean).

<a id="lb09"></a>

### 10 · Exchange, correlation and approximations (LB09)

[First draft](../../book/chapters/ten.tex) · [PDF](../../book/lattice-dft.pdf#page=144). The chapter calculates the correlation energy three ways. One [bond correction](../../DFT/Lattice/Bridge/Coupling/Instability.lean) favours charge transfer at zero bias. A [variational approximation](../../DFT/Lattice/Bridge/Coupling/Frozen.lean) has the exact minimum and susceptibility at balance, yet a mixture lowers its energy at an intermediate density.

Use the [Hartree convention](../../DFT/Lattice/KohnSham/Hartree.lean), [adiabatic connection](../../DFT/Lattice/KohnSham/AdiabaticConnection.lean) and [fluctuation–dissipation formula](../../DFT/Lattice/KohnSham/ACFD.lean).

- **A.** [Follow the asymmetric dimer at fixed density from zero to strong interaction](../formalization-log.md#coupling). Compare the coupling integral, pair correlations and response integral for the same energy. Keep the one-electron self-interaction check explicit.
- **B.** [Test local and bond corrections](../formalization-log.md#coupling) on dimers with matched site occupations and different bond correlations. Ask which exact constraints survive, including spin scaling, size consistency and the atomic limit. Try a nearest-neighbour correction.

<a id="lb10"></a>

### 11 · Fractional charge, fractional spin and the gap (LB10)

[First draft](../../book/chapters/eleven.tex) · [PDF](../../book/lattice-dft.pdf#page=158). The chapter starts with four energy costs of one, two, three and four in units of the hopping. The [fixed-bias separation proof](../../DFT/Lattice/Bridge/DimerLimit/Separation.lean) explains how the nearly empty site determines a finite orbital gap, and which charge the hopping selects at the threshold.

Connect [sector mixing](../../DFT/Lattice/KohnSham/FractionalNumber.lean), [Janak's derivative](../../DFT/Lattice/KohnSham/Janak.lean) and the [fundamental gap](../../DFT/Lattice/KohnSham/FundamentalGap.lean).

- **A.** [Draw the lower convex hull of sector energies](../formalization-log.md#fractional) for repulsive and attractive Hubbard clusters. Derive the condition for adjacent sectors to mix and find a physical example that skips a sector.
- **B.** [Vary total charge and spin together on one atom and two separated fragments](../formalization-log.md#fractional). Reconstruct the flat regions and jumps, then compare the charge gap, KS orbital gap and neutral excitation energy.

<a id="lb11"></a>

### 12 · Ensemble DFT for excited states (LB11)

[First draft](../../book/chapters/ensemble.tex) · [PDF](../../book/lattice-dft.pdf#page=171). Develop the [Gross–Oliveira–Kohn principle](../../QM/Finite/Ensemble/Variational.lean), [fixed and relaxed searches](../../DFT/Scope/WeightedSearch.lean) and [dimer excitations](../../DFT/Lattice/Bridge/HubbardDimerEnsemble.lean) from D16–D18. [ED1–ED5](../formalization-log.md#ensemble-inversion) connect [weight-dependent energy levels](https://arxiv.org/abs/1812.02461) to [extended $N$-centred ensembles](https://arxiv.org/abs/2402.07161).

- **A.** Recover a singlet excitation both from a weight derivative and from a response pole. Explain what happens when the transition density vanishes or a multiplet must receive equal weights.
- **B.** Separate the interaction within each ensemble member from spurious cross terms in the Hartree energy of the averaged density. Quantify the resulting error in an excitation and compare two choices of ensemble exchange.

**Calculation for ED2–ED3.** Put two electrons in the three singlets of a noninteracting dimer with hopping $t>0$. Give the lowest, middle and upper singlets weights $1-p-q\ge p\ge q\ge0$. At half-imbalance $x=(n_0-n_1)/2$, derive the proposed KS orbital gap

$$
g_s(x;p,q)=\frac{2t}{\sqrt{1-(x/d)^2}},\qquad d=1-p-2q,\qquad -d<x<d .
$$

The middle singlet puts one electron in each orbital. The other two give opposite imbalances. Work out the collapsed case $d=0$ separately. Compare the weight derivative of the minimized total energy at fixed external field with the partial derivative of a functional at fixed $x$. For the D18 benchmark [ED3](../formalization-log.md#ensemble-inversion) supplies the search and derivative proofs.

<a id="lb12"></a>

### 13 · Why self-consistency converges or oscillates (LB12)

[First draft](../../book/chapters/thirteen.tex) · [PDF](../../book/lattice-dft.pdf#page=180). The chapter shows how the energy can stop changing during a two-cycle. The [stopping test and cubic mixing step](../../DFT/Lattice/Bridge/Mixing/Accuracy.lean) compare the residual with the actual error. The [uniform-gap theorem](../../QM/ManyBody/SCF/RoothaanProjection.lean) proves finite total length along each parity subsequence of the undamped Roothaan iteration.

Compare [regularized KS iteration](../../DFT/Lattice/KohnSham/RegularizedKS.lean), [its limiting densities](../../DFT/Lattice/KohnSham/MyksodaEnsemble.lean) and [Roothaan cycles](../../QM/ManyBody/SCF/RoothaanCycle.lean).

- **A.** Differentiate the [restricted Hartree update](../formalization-log.md#iteration) at a dimer fixed point. Locate the linear instability and the interval of stable mixing parameters. Exhibit a two-cycle where possible.
- **B.** Compare damping, regularization and finite temperature on that same example. Track which field or density is selected as the regularization vanishes. Separate convergence of energies, densities and potentials.

<a id="variables"></a>

## III. What should the basic variables be?

<a id="lb13"></a>

### 14 · Spin-density functional theory (LB13)

[First draft](../../book/chapters/fourteen.tex) · [PDF](../../book/lattice-dft.pdf#page=199). The [fixed-particle ensemble criterion](../../DFT/Lattice/RDMFT/LocalSpin.lean) treats an arbitrary finite lattice. The [connection to Chapter 13](../../DFT/Lattice/Bridge/Mixing/Spin.lean) identifies the spin distortion of the best collinear determinant with the amplitude of the undamped charge cycle.

Start with [scalar and magnetic fields](../../DFT/Lattice/Spin/Field.lean), [spin-resolved uniqueness](../../DFT/Lattice/Spin/Resolved.lean) and [spin scaling](../../DFT/Lattice/KohnSham/SpinScaling.lean).

- **A.** Compare total charge, spin-resolved charge and the local spin matrix at a [Hubbard dimer crossing](../formalization-log.md#magnetization). Work out the field ambiguities at fixed magnetization and at complete polarization.
- **B.** Allow noncollinear fields. [Classify fields leaving a given spinor state invariant on a dimer](../formalization-log.md#spinor-dimer), then test how spin–orbit hopping changes the answer. Connect the local matrix positivity condition to P1.

<a id="lb14"></a>

### 15 · Currents, gauge freedom and orbital magnetism (LB14)

[First draft](../../book/chapters/fifteen.tex) · [PDF](../../book/lattice-dft.pdf#page=219). The [equal-hopping triangle](../../DFT/Lattice/Bridge/Current/Equal.lean) admits two fluxes despite a nondegenerate ground state. The [finite change of a bond phase](../../DFT/Lattice/Bridge/Current/Phase.lean) shows why the current alone does not give the energy of the same trial state in a new field.

Use [Peierls phases](../../QM/Finite/Peierls.lean) and the [lattice flux programme](flux-phase-k8.md).

- **A.** [Remove phases on a spanning tree](../formalization-log.md#flux-ring) and identify the remaining loop fluxes. For a one-electron ring derive the persistent current from the energy on each branch and take one-sided limits at crossings.
- **B.** Fix the hopping magnitudes. Which potentials and fluxes can be reconstructed from charges and physical bond currents? Compare with using the complex bond density matrix. Use the [two-branch theorem and triangle example](../formalization-log.md#current-ring) to distinguish gauge changes, periodicity and distinct solutions on different current branches.

<a id="lb15"></a>

### 16 · Thermal DFT and cooling (LB15)

[First draft](../../book/chapters/sixteen.tex) · [PDF](../../book/lattice-dft.pdf#page=237). At fixed density, cooling selects the energy minimizer of greatest entropy. On the hopping square we can also determine which potential is selected. The [endpoint calculation](../../DFT/Lattice/Bridge/SquareCooling/Crossover.lean) shows how a field change proportional to temperature sets the limiting mixture at either crossing.

Connect [Gibbs variation](../../QM/Finite/GibbsVariational.lean), the [thermal range of observables](../../DFT/Scope/Thermal.lean) and [selection at fixed density](../../DFT/Lattice/KohnSham/ThermalSelection.lean) in D11–D15.

- **A.** [Invert the same dimer in canonical and grand canonical ensembles](../formalization-log.md#thermal-dimer). Identify the scalar directions in each case. Derive a local conditioning estimate using the thermal susceptibility on the remaining fields.
- **B.** [Compare cooling at fixed fields with cooling at fixed density](../formalization-log.md#square-cooling) on the [thermal square](../../DFT/Lattice/Bridge/ThermalSquare.lean). When the limiting density has several supporting potentials, determine whether the fitted fields converge and what selects the limit.

<a id="lb16"></a>

### 17 · Electrons coupled to light and vibrations (LB16)

[First draft](../../book/chapters/seventeen.tex) · [PDF](../../book/lattice-dft.pdf#page=256). The [full oscillator functional](../../DFT/Scope/Photon/Functional.lean) gives the displacement cost, bounds on the relaxed energy and the uncoupled reference fields. The four-state calculation shows how removing the oscillator from the response produces a pole in the electronic kernel. The last two sections distinguish a prescribed nuclear path from motion of a quantum nuclear wave packet.

Begin with the [electron–photon dimer](../../DFT/Scope/PhotonDimer.lean), [prescribed slow motion](../../QM/Finite/Adiabatic.lean) and [coupled Born–Oppenheimer dynamics](../../QM/Finite/BornOppenheimer.lean).

- **A.** Take electronic imbalance and oscillator displacement as the basic pair. Use the [complete ground-state range](../formalization-log.md#photon-range) to eliminate the source, recover both fields and distinguish cutoff convergence of the balance equation from convergence of the two densities.
- **B.** Compare a photon mode with a local lattice vibration, writing out the coupling and any quadratic counterterm. Which mixed response poles are absent from an electronic static KS description? Use the [first oscillator cutoff](../formalization-log.md#polariton) to follow the strength of both lines through resonance.

<a id="broken"></a>

## IV. Broken symmetry, superconductivity and Bose condensation

Read [Oliveira, Gross and Kohn](https://doi.org/10.1103/PhysRevLett.60.2430), the [zero-temperature representability paper](https://doi.org/10.1103/PhysRevB.99.024502) and [Griffin](https://arxiv.org/abs/cond-mat/9511101) alongside [G1–G20](superconductivity-2026-12.md). Separate the choice of basic variables from the choice of auxiliary Hamiltonian. In particular, Griffin's formulation allows off-diagonal fields. A displaced ideal gas is one restricted reference to test.

<a id="lb17"></a>

### 18 · How can a number-conserving state be ordered? (LB17)

[First draft](../../book/chapters/eighteen.tex) · [PDF](../../book/lattice-dft.pdf#page=279). In the collective sector a [bound using a trial state at half the field](../../DFT/Lattice/Bridge/Collective/Soft.lean) explains why even a penalty growing as the square root of the volume allows a saturated quasiaverage. An extensive nonlocal penalty suppresses it.

Return to the [pair matrix](#lb33). How can its leading eigenvalue reveal order when the expectation of a pair annihilator vanishes?

Start with [η pairing](../../QM/ManyBody/EtaPairing.lean), [finite-volume pair sources](../../QM/ManyBody/Pairing/Source.lean) and a [repulsive Bose mode](../../QM/ManyBody/Bose/Order.lean).

- **A.** Contrast a vanishing anomalous expectation with a macroscopic eigenvalue of the two-particle matrix. Compare with the boson one-particle matrix. Derive the phase factors of the two order parameters and their conjugate sources under a common particle-number rotation. Compare the [charge laws](../../DFT/Lattice/Bridge/Collective/Charge.lean) with the [Bose number condensate](../../DFT/Lattice/Bridge/Collective/Condensate.lean).
- **B.** For a specified family of finite systems compare source removal, volume growth and cooling in different orders. Compute the susceptibility before taking the limit. Determine what extra hypotheses would relate off-diagonal long-range order to a nonzero quasiaverage. The [collective sector](../formalization-log.md#collective) gives both outcomes by changing only the number penalty.

<a id="lb18"></a>

### 19 · Superconducting DFT (LB18)

[First draft](../../book/chapters/nineteen.tex) · [PDF](../../book/lattice-dft.pdf#page=297). [Full pair measurements](../../DFT/Lattice/Bridge/PairingCompletion.lean) and [onsite measurements](../../DFT/Lattice/Bridge/Onsite/Criterion.lean) give different tests. The chapter follows both examples through cooling and compares the static approximation with the finite-frequency gap equation.

Follow [G9–G15](superconductivity-2026-12.md#scdft) from the [Bogoliubov vacuum](../../QM/ManyBody/BogoliubovVacuum.lean) to [two paired sites](../../DFT/Lattice/Bridge/PairedSiteDensities.lean) and [thermal inversion](../../QM/ManyBody/Pairing/ThermalInverse.lean).

- **A.** Derive the Nambu matrix, particle–hole constraints and Bogoliubov–de Gennes equations. Separate completion of a generalized projector from realization at prescribed hopping. Redo the [two-site completion test](../../DFT/Lattice/Bridge/PairingCompletion.lean) when only onsite pairing is observed. The [onsite criterion](../formalization-log.md#onsite-completion) and [fixed-hopping construction](../../DFT/Lattice/Bridge/Onsite/Parent.lean) show why the full-data obstruction disappears in the example. Compare with [all pure states of definite parity](../../DFT/Lattice/Bridge/Onsite/SimpleParity.lean) and the [staggered fixed-hopping counterexample](../formalization-log.md#staggered).
- **B.** Compare a simple quadratic ground state, a [degenerate ground ensemble](../../DFT/Lattice/Bridge/PairingEnsemble.lean) and a positive-temperature reference at the same data. The [staggered family](../formalization-log.md#staggered) gives an explicit cooling limit and a [static gap model](../../DFT/Lattice/Bridge/Staggered/Metastability.lean) with a metastable normal solution. Extend the perturbative projector deficit to several pair channels and ask which fitted fields must remain nonlocal. Relate the static susceptibility to the [linearized gap equation](../../QM/Green/Superconductivity/Eliashberg.lean) under explicit approximation assumptions.

<a id="lb19"></a>

### 20 · Griffin's two-density theory (LB19)

[First draft](../../book/chapters/twenty.tex) · [PDF](../../book/lattice-dft.pdf#page=321). The [thermal inverse](../../DFT/Lattice/Bridge/BoseLattice/Inverse.lean) and [ground-state construction](../../DFT/Lattice/Bridge/BoseLattice/Pairing.lean) distinguish strictly positive depletion from the coherent boundary. The intermediate-temperature question for local repulsion is still open.

Take $n_i=\langle b_i^\dagger b_i\rangle$, $\Phi_i=\langle b_i\rangle$ and $d_i=n_i-|\Phi_i|^2$. Follow the [one-mode calculation](../../DFT/Lattice/Bridge/BoseMode.lean) to [thermal inversion](../../DFT/Lattice/Bridge/BoseLattice/Inverse.lean) and the [ground-state ranges](../../DFT/Lattice/Bridge/BoseLattice/Pairing.lean).

- **A.** At fixed hopping compare linear sources, a uniform onsite pair field and unrestricted symmetric pairing. Derive how displacement and squeezing contribute separately. Include zero depletion, stability boundaries and the [magnetic four-site obstruction](../../DFT/Lattice/Bridge/BoseLattice/FluxRange.lean).
- **B.** For interacting targets compare the physical and fitted sources as the volume grows. Contrast the [momentum model](../../DFT/Lattice/Bridge/BoseCubic/Repulsive/Inverse.lean) with [local repulsion](../../DFT/Lattice/Bridge/BoseCubic/Local/Source.lean). What can be said at intermediate temperature? Keep the finite-volume, infinite-volume and continuum statements separate.

<a id="lb20"></a>

### 21 · When is a Cooper pair a boson? (LB20)

[First draft](../../book/chapters/twentyone.tex) · [PDF](../../book/lattice-dft.pdf#page=342). The [constrained searches](../../DFT/Lattice/Bridge/HardCore/Search.lean) agree in the paired subspace. Single-electron hopping requires [dressed states](../../DFT/Lattice/Bridge/HardCore/Dressed.lean). The closing table distinguishes the thermal and ground-state tests.

Use the [paired-site Hamiltonian](../../DFT/Lattice/Bridge/PairedSites.lean) as a common example. Compare with the [partial particle–hole transformation](../../QM/ManyBody/Lattice/HubbardParticleHole.lean), which provides another route to a spin problem.

- **A. [An exact common model](../formalization-log.md#hard-core).** Restrict each fermion site to the empty and doubly occupied states. Identify them with the empty and occupied states of a hard-core boson. Prove the operator correspondence

  $$
  b_i^\dagger \longleftrightarrow c_{i\uparrow}^\dagger c_{i\downarrow}^\dagger,
  \qquad m_i=\langle b_i^\dagger b_i\rangle=n_i^{\rm f}/2,
  \qquad \Phi_i=\langle c_{i\downarrow}c_{i\uparrow}\rangle .
  $$

  Show that onsite sources, pair hopping and density interactions give equivalent constrained searches for these variables in the restricted space. Derive $|\Phi_i|^2\le m_i(1-m_i)$ from the local two-state density matrix. Compare with $|\Phi_i|^2\le m_i$ for ordinary bosons. Test equality on a product state and strict inequality on an entangled pair of sites.

- **B. [Where does the equivalence end?](../formalization-log.md#hard-core)** Ordinary single-electron hopping can leave the restricted space. For an attractive Hubbard dimer with a gap to broken pairs, derive the effective pair hopping through second order and bound the neglected weight. Compare with lifting the hard-core constraint on the boson side. Then follow the reference fields and excitation gaps at fixed data down to zero temperature using [fermion cooling](../../DFT/Lattice/Bridge/Cooling/Spectrum.lean) and [Bose cooling](../../DFT/Lattice/Bridge/BoseLattice/Cooling.lean).

The chapter should end with a table the reader can reconstruct. For each row give the exact range of data where known, the source of any obstruction and a smallest counterexample. Leave unknown entries open.

| System | Data to prescribe | Change one assumption |
|---|---|---|
| Superconductor | Site charges and full anomalous matrix | Keep only onsite pairing, or allow changes of the normal hopping. |
| Hard-core pairs | Pair density and complex pair amplitude | Allow virtual singly occupied fermion sites. |
| Ordinary bosons | Total density and condensate amplitude | Permit squeezing or vary the spatial range of pairing. |
| Each reference | Same data at successive temperatures | Compare thermal fits with simple ground states and ground ensembles. |

Two cautions belong beside the table. Onsite pair amplitudes leave part of the superconducting data unspecified. A hard-core boson has a two-dimensional local space, whereas the ordinary Bose ladder is unbounded. Both distinctions affect representability.

<a id="dynamics"></a>

## V. Time-dependent densities, excitations and transport

<a id="lb21"></a>

### 22 · What can density spectroscopy see? (LB21)

[First draft](../../book/chapters/twentytwo.tex) · [PDF](../../book/lattice-dft.pdf#page=358). [Opposite fields](../../DFT/Lattice/Bridge/Spectroscopy/Sign.lean) give identical linear density responses. The [sixth derivative](../../DFT/Lattice/Bridge/Spectroscopy/Difference.lean) after a local step and the [first moment](../../DFT/Lattice/Bridge/Spectroscopy/Hopping.lean) of a hopping probe distinguish them.

Connect [Kubo response](../../QM/Finite/Kubo.lean), [fluctuation–dissipation](../../QM/Finite/FluctuationDissipation.lean) and [HS1–HS5](../formalization-log.md#hk-spectroscopy).

- **A.** Derive the retarded density response as a sum over transitions. Obtain the lattice first-moment sum rule from a double commutator. Check it on the asymmetric dimer and follow a transition whose residue vanishes at symmetry.
- **B.** Apply the hierarchy of moments to the square. Separate what can be learned from the stationary density, all linear probes and a finite quench. Compare with reconstruction from a one-electron addition or removal spectrum in LB28.

<a id="lb22"></a>

### 23 · Conventional time-dependent DFT (LB22)

[First draft](../../book/chapters/twentythree.tex) · [PDF](../../book/lattice-dft.pdf#page=377). The new [cut bound and empty-site proofs](../../DFT/Lattice/TDDFT/ChargeCut.lean) show why checking every boundary current still leaves a phase condition. The [local theorem](../../DFT/Lattice/TDDFT/Existence.lean) fixes the potential from a regular compatible initial state.

Build up from the [dimer speed limit](../../DFT/Lattice/TDDFT/Dimer.lean) to [local existence](../../DFT/Lattice/TDDFT/Existence.lean), [continuation](../../DFT/Lattice/TDDFT/Global.lean) and [ensemble KS dynamics](../../DFT/Lattice/TDDFT/Ensemble.lean).

- **A.** Derive the continuity and force-balance equations for a graph. Resolve the time-dependent scalar gauge and initial density and current compatibility. Compare a Rabi trajectory passing through a singular time with an [impossible acceleration](../../DFT/Lattice/TDDFT/Prop9General.lean).
- **B.** Generalize the two-site speed bound to the charge in a subset of sites using only the bonds across its boundary. Are such inequalities sufficient on a tree? Look for a missing phase or initial-state condition on the smallest graph.

<a id="lb23"></a>

### 24 · Geometric time-dependent DFT (LB23)

[First draft](../../book/chapters/twentyfour.tex) · [PDF](../../book/lattice-dft.pdf#page=397). The [exact field](../../DFT/Lattice/TDDFT/Geometric/SquareInverse.lean) separates the three independent velocity corrections. The resulting boundedness criterion concerns a family of instantaneous preparations. General nonlinear histories through a singular square remain open.

Follow [GT1–GT8](../formalization-log.md#geometric-foundations) and the [finite-lattice paper](https://arxiv.org/abs/2601.07719).

- **A.** Solve both inverse problems at the same dimer state. With $\Psi=(1,i)/\sqrt2$, evaluate the two constraint matrices and the allowed initial density velocities. Explain the different corrections to Schrödinger evolution.
- **B.** On the square, keep the density and currents fixed as the initial determinant varies. Quantify how the geometric inverse grows near the exceptional state. Determine which target paths admit bounded multipliers there and which require a change of state.

<a id="lb24"></a>

### 25 · Double excitations, memory and initial-state dependence (LB24)

[First draft](../../book/chapters/response.tex) · [PDF](../../book/lattice-dft.pdf#page=416). Use the [exact dimer kernel](../../DFT/Lattice/Bridge/HubbardDimerKernel.lean) and [scalar pole criterion](../../DFT/Lattice/KohnSham/KernelPoles.lean). [DE1–DE5](../formalization-log.md#dark-line) connect [dimer linear response](https://arxiv.org/abs/1802.09988) to the ensemble construction of LB11.

- **A.** Transform a pole of the exact kernel into a causal time-domain term. Reproduce the two dimer transitions with an auxiliary dynamical variable and test what happens to their strengths in a static approximation.
- **B.** Move to two independent charge channels on a trimer. When does a vanishing eigenvalue of the response produce a pole of the matrix kernel? Check cancellations, dark states and dependence on the choice of initial KS state.

**Calculation for DE1–DE2.** In the covalent singlet, even ionic and odd ionic basis, take hopping $t>0$, repulsion $U\ge0$ and site potentials $(\delta/2,-\delta/2)$. The bias couples the two ionic configurations of opposite parity.

$$
H=\begin{pmatrix}0&-2t&0\\-2t&U&\delta\\0&\delta&U\end{pmatrix},
\qquad D=\hat n_0-\hat n_1=2\partial_\delta H .
$$

With $S_0,S_1,S_2$ ordered by singlet energy, reproduce the [checked formulas](../formalization-log.md#dark-line). At $\delta=0$, the upper gap is $\sqrt{U^2+16t^2}$ while the transition from $S_0$ to $S_2$ is dark for $D$. For small bias, derive

$$
|\langle S_2(\delta)|D|S_0(\delta)\rangle|^2
=\frac{U^2}{t^2(U^2+16t^2)}\,\delta^2+O(\delta^4).
$$

Follow the same eigenstate in the ensemble energy. Its weight derivative can give an excitation even when there is no corresponding pole in the linear density response. Distinguish a state connected to a double excitation at $U=0$ from a pure doubly excited determinant at finite $U$.

<a id="lb25"></a>

### 26 · Polarization and charge pumping (LB25)

[First draft](../../book/chapters/twentysix.tex) · [PDF](../../book/lattice-dft.pdf#page=429). The [exact counter readings](../../QM/Finite/Topology/Pump/Charge.lean) approach opposite integers even at fixed finite size. For the [graph extension](../../QM/Finite/Topology/Pump/Graph.lean) one may fix all chord currents independently of the zero-sum site rates.

Join the [SSH chain](../../QM/Finite/Topology/SSH.lean), [Wannier centres](../../QM/Finite/Topology/WannierCentre.lean) and [Chern numbers](../../QM/Finite/Topology/Chern/Grid.lean) through [TP1–TP5](../formalization-log.md#charge-pumping).

- **A.** Derive the integer transported by a filled Rice–Mele band. Give separate arguments for the topology of instantaneous projectors and the current of an evolving state. Track the dependence on system size and driving time.
- **B.** Compare two reflected cycles and identify which local data fail to distinguish their circulation. Generalize the missing current on a ring to independent cycles of a connected graph. Specify which hoppings and initial states differ between examples.

<a id="related"></a>

## VI. Related approaches and the limits of lattice models

<a id="lb26"></a>

### 27 · Reduced density-matrix functional theory (LB26)

[First draft](../../book/chapters/twentyseven.tex) · [PDF](../../book/lattice-dft.pdf#page=447). The [four-orbital example](../../DFT/Lattice/RDMFT/Witness.lean) separates idempotency from uniqueness of the field. The [real dimer disk](../../DFT/Lattice/Bridge/Natural/Inverse.lean) covers pure and mixed minima, the boundary and the zero-hopping threshold. The spectral discussion uses the proved small sectors of the generalized Pauli problem.

Use the [pair search](#lb33) to identify what must still be minimized when only the one-body matrix is prescribed.

Compare [Coleman's characterization](../../DFT/Lattice/RDMFT/Coleman.lean), [one-body stabilizers](../../DFT/Lattice/RDMFT/Stabilizer.lean), [KS obstructions](../../DFT/Lattice/RDMFT/KohnSham.lean) and [generalized Pauli constraints](pauli-constraints-2026-12.md).

- **A.** Invert the [dimer one-body disk](../formalization-log.md#natural-dimer). Compare a local external potential with a general one-body operator. Determine the role of pinned occupations and the extra freedom allowed by ground-state degeneracy.
- **B.** Solve a two-electron singlet search in natural orbitals, including the relative phases left undetermined by occupations. Compare with the [spin-restricted Müller functional](../../DFT/Lattice/Bridge/Natural/Comparison.lean). Use B7 to show where pure-state and ensemble domains separate beyond two electrons.

<a id="lb27"></a>

### 28 · Determinants, perturbation theory and correlated wavefunctions (LB27)

[First draft](../../book/chapters/twentyeight.tex) · [PDF](../../book/lattice-dft.pdf#page=468). The chapter follows the optimal orbitals through [spin projection](../../DFT/Lattice/Bridge/SpinBreaking/Projection.lean), then compares a vanishing denominator with a finite pair amplitude. It counts every double substitution on two independent fragments and derives the [crossing](../../QM/ManyBody/Wavefunction/CIDCrossing.lean) at U = 8t, including the competing parallel spins and the identical site charges.

Follow [Hartree–Fock](../../QM/ManyBody/HartreeFock.lean), [MP2](../../QM/ManyBody/Wavefunction/MP2.lean), [cluster exponentials](../../QM/ManyBody/Wavefunction/Exponential.lean) and [two disconnected dimers](../../QM/ManyBody/Wavefunction/TwoDimerCID.lean).

- **A.** Compare restricted and unrestricted Hartree–Fock, configuration interaction, coupled cluster and the exact singlet on the same dimer. Locate the [spin instability](../formalization-log.md#spin-breaking) and compare projection before and after variation. Compare energies, densities, spin and double occupation as hopping vanishes.
- **B.** Separate two such fragments and test size consistency alongside LB07. Track the small denominator of perturbation theory as the reference gap closes. Which failures remain visible in the density alone? Follow the [crossing in the full doubles space](../../QM/ManyBody/Wavefunction/CIDCrossing.lean).

<a id="lb28"></a>

### 29 · Green's functions and self-energies (LB28)

[First draft](../../book/chapters/twentynine.tex) · [PDF](../../book/lattice-dft.pdf#page=486). The [finite spectral sum](../../QM/Green/Lehmann.lean) gives the density and energy. The dimer distinguishes a local cancellation from a zero eigenvalue. The square illustrates [local reconstruction](../../QM/Green/LocalGreen.lean). A paired grid and [one complex sample](../../DFT/Lattice/Bridge/Propagator/Imaginary.lean) retain different information. The chapter closes with finite-grid stationarity and an inverse with two branches.

Compare the equal-time [two-particle matrix](#lb33) with the information in a [two-particle propagator](../../QM/Green/TwoParticle.lean).

Use the [Lehmann representation](../../QM/Green/Lehmann.lean), [local reconstruction](../../QM/Green/LocalGreen.lean), [Sham–Schlüter equation](../../DFT/Lattice/KohnSham/ShamSchluter.lean) and [finite-grid functionals](../../QM/Green/LuttingerWard.lean).

- **A.** Compute the addition and removal poles, residues, zeros and self-energy on the Hubbard dimer. Compare the spectral gap, KS gap and neutral excitations. Return to the square and ask which local Green's-function moments recover the hidden field at fixed interaction. See the [single-site formula](../formalization-log.md#propagator).
- **B.** Derive the density-matching equation for a static local potential from a specified self-energy. Compare exact, exchange and screened approximations. State where frequency discretization enters, which sum rules hold and where uniqueness needs a hypothesis on the interaction. Compare the [paired grid](../../DFT/Lattice/Bridge/Propagator/Match.lean) to a [single complex value](../../DFT/Lattice/Bridge/Propagator/Imaginary.lean).

<a id="lb29"></a>

### 30 · Strong correlation, magnetism and lattice models (LB29)

[First draft](../../book/chapters/thirty.tex) · [PDF](../../book/lattice-dft.pdf#page=505). Two virtual hops give the spin Hamiltonian with a [finite-cluster error bound](../../QM/ManyBody/Lattice/Exchange/Error.lean). A [chemical-potential plateau](../../QM/ManyBody/Lattice/Exchange/Plateau.lean) need not produce a charge pattern. The chapter compares Lieb, Lieb–Mattis, Nagaoka and Mermin–Wagner, and resolves a [vanishing staggered field](../../DFT/Lattice/Bridge/SpinBreaking/FieldScale.lean) on the scale of the triplet gap.

Bring together [Hubbard magnetism](lattice-models-2026-12.md), [spin order](../../QM/ManyBody/Lattice/MerminWagner.lean) and [lattice flux](flux-phase-k8.md).

- **A.** Recover antiferromagnetic exchange from the repulsive Hubbard dimer at large interaction. Lift the argument to a half-filled bipartite cluster with [controlled errors](../formalization-log.md#exchange). Compare the spin predicted by Lieb's theorem with the broken-symmetry determinant in LB27.
- **B.** Contrast a charge gap with spin order, a staggered response and a finite-size spin gap. Compare the assumptions behind Lieb, Nagaoka and Mermin–Wagner. Develop a density-functional diagnostic for a Mott gap at uniform site density. See the [chemical-potential plateau](../../QM/ManyBody/Lattice/Exchange/Plateau.lean) and [staggered response](../../DFT/Lattice/Bridge/SpinBreaking/FieldScale.lean).

<a id="lb30"></a>

### 31 · Embedding and fragment functionals (LB30)

[First draft](../../book/chapters/thirtyone.tex) · [PDF](../../book/lattice-dft.pdf#page=523). On a four-site chain the [static construction](../../QM/Finite/Embedding/Minimal.lean) and [frequency-dependent minimum](../../DFT/Lattice/Bridge/Embedding/Hybridization.lean) answer different questions. Three samples recover the free positive hoppings. In a centered impurity problem, [opposite interactions](../../DFT/Lattice/Bridge/Embedding/Duality.lean) agree at every imaginary frequency and disagree on double occupation.

Start from [Schmidt decomposition](../../QM/Finite/Schmidt.lean), [band nearsightedness](../../QM/Finite/Bands/Nearsightedness.lean) and [thermal Green's functions](../../QM/Green/Thermal.lean).

- **A.** Partition a free chain into fragment and environment. Construct the [exact finite bath](../../QM/Finite/Embedding/Split.lean) for a Slater determinant from the occupied projector. Count the bath orbitals and follow the construction through a completely full or empty fragment mode.
- **B.** Compare matching fragment charges, the fragment one-body matrix and the local Green's function on a four-site Hubbard chain. Relate the three choices to partition DFT, density-matrix embedding and dynamical mean-field theory. Find an observable each match leaves uncertain and specify the interaction subtraction. See the [chain examples and interacting impurity](../formalization-log.md#embedding).

<a id="lb31"></a>

### 32 · The thermodynamic limit (LB31)

[First draft](../../book/chapters/thirtytwo.tex) · [PDF](../../book/lattice-dft.pdf#page=539). A [single spectral gap](../../QM/Finite/Bands/Boundary/Locality.lean) suffices for the interior estimate. A [metallic ring](../../QM/Finite/Bands/Response/Wave.lean) has a common longest-wave limit even when its uniform response depends on the cooling schedule. In a [dimer array](../../QM/Finite/Bands/Response/Inverse.lean) the reciprocal response diverges even away from the constant mode.

Link [Bloch decomposition](../../QM/Finite/Bands/Bloch.lean), [locality](../../QM/Finite/Bands/Nearsightedness.lean) and the [Bose volume limits](superconductivity-2026-12.md#bose-volume).

- **A.** Increase the number of cells at fixed spacing. Bound the boundary contribution to the energy per site of a finite-range model. Compare periodic and open chains, then [local density changes near and far from an edge](../formalization-log.md#boundary).
- **B.** Ask which finite-volume inverse estimates are uniform. Compare a band insulator, a partially filled band and a source-selected ordered phase. Track the [wavevector, temperature and volume limits](../formalization-log.md#bulk-response) of the susceptibility before claiming a bulk inverse.

<a id="lb32"></a>

### 33 · From a lattice to a molecule (LB32)

[First draft](../../book/chapters/thirtythree.tex) · [PDF](../../book/lattice-dft.pdf#page=553). The [alternating density](../../QM/ManyBody/Torus/Ring/Inverse/Instability.lean) and [interacting inverse](../../DFT/Continuum/Torus/Grid/Inverse/Ring.lean) explain the importance of a uniform field bound. The [mesh estimate](../../DFT/Continuum/General/Inversion/Dissociation/MeshLimit.lean) is uniform for exact exponential tails. An [estimate of relative density curvature](../../DFT/Continuum/General/Inversion/Dissociation/Hydrogen.lean) is still needed for the exact molecule.

Use the [interacting ring limit](../../DFT/Continuum/Torus/Grid/Functional.lean), [two-electron inversion](../../DFT/Continuum/General/Inversion/Variation.lean) and [DS1–DS5](../ROADMAP.md#ks-dissociation).

- **A.** Refine the mesh at fixed physical length. Derive the scaling of hopping, site charges and site potentials. Starting from F2, ask when convergence of energies and densities entails convergence of representing potentials, including a [failure of uniform inverse bounds](../formalization-log.md#mesh-inverse).
- **B.** Follow the step between separated fragments from the two-site charge-transfer problem to two continuous density tails. Compare the [uniform mesh limit and the information lost on two sites](../formalization-log.md#resolved-barrier). State the relative derivative estimates needed to use the inversion formula in a dilute bond.

<a id="guide"></a>

## From the blueprint to a book

### Examples that return

| Example | First calculation | What changes on a second reading? |
|---|---|---|
| Two groups of three sites | Compare pair constraints in LB33. | Tilt the energy against the group population to find the potential in LB04. |
| Biased dimer | Invert one electron's charge imbalance in LB01. | A prescribed rate of change introduces a speed limit in LB22. Geometric evolution changes that constraint in LB23. |
| Hubbard dimer | Solve the singlet at fixed density in LB08. | In LB11 and LB24 the same excitation can appear in the ensemble energy and disappear from a spectrum. In LB27 the restricted determinant becomes unstable. |
| Triangle and cuboctahedron | Mix degenerate ground states in LB06. | Change the permitted amplitudes or the prescribed weights in LB07 and LB11. |
| Penz–van Leeuwen square | Vary the field without changing the state in LB05. | Try cooling, a density pulse, a nearby initial determinant and a particle-addition probe in LB15, LB21, LB23 and LB28. |
| Two paired sites | Test projector completion in LB18. | Change the local Hilbert space in LB20 and ask what a boson reference can reproduce. |
| Ring with flux | Move phases between bonds in LB14. | Compare circulating currents in LB25, then increase the circumference in LB31 or refine the mesh in LB32. |

### Where to start in the blueprint

| Chapters | Source material |
|---|---|
| LB01–04 | [Finite quantum mechanics](../../blueprint/src/chapters/qm_basic.tex), [fermions](../../blueprint/src/chapters/fermions.tex), [finite functional theories](../../blueprint/src/chapters/unified.tex) |
| LB33 | [Two-particle matrices and the six-mode example](../../blueprint/src/chapters/qm_many_body.tex) |
| LB05–12 | [HK](../../blueprint/src/chapters/hohenberg_kohn.tex), [genericity](../../blueprint/src/chapters/generic.tex), [generic theorem](../../blueprint/src/chapters/main_theorem.tex), [KS and ensembles](../../blueprint/src/chapters/kohn_sham.tex) |
| LB13–16 | [Spin](../../blueprint/src/chapters/spin.tex), [minimal coupling](../../blueprint/src/chapters/qm_basic.tex), [thermal and photon problems](../../blueprint/src/chapters/unified.tex) |
| LB17–20 | [Many-body theory, pairing and Bose inversion](../../blueprint/src/chapters/qm_many_body.tex), [pairing kernels](../../blueprint/src/chapters/qm_green.tex) |
| LB21–25 | [TDDFT](../../blueprint/src/chapters/tddft.tex), [response kernels](../../blueprint/src/chapters/kohn_sham.tex), [bands and topology](../../blueprint/src/chapters/qm_basic.tex) |
| LB26–32 | [Many-body methods](../../blueprint/src/chapters/qm_many_body.tex), [Green's functions](../../blueprint/src/chapters/qm_green.tex), [continuum theory](../../blueprint/src/chapters/continuum.tex) |

### Writing and verification

1. **Start with a physical question.** Give the Hamiltonian, units, boundary conditions and a small calculation before introducing the general theorem. Ask the reader to predict what happens if one assumption is removed.
2. **State the inverse problem explicitly.** Record the allowed states and fields, observed quantities, gauge, interaction, hopping and ensemble. Distinguish existence of a state, existence of a representing field and uniqueness of that field.
3. **Give a readable proof.** Separate the physical argument from long algebra. When a chapter needs a new Lean result, pause writing, state the result in the blueprint and follow the [review process](../AGENTS.md). Prove and check the result before resuming the chapter. Link the claim to its checked declaration, including the hypotheses. Mark any conjecture, conditional extension or numerical illustration. Reuse the [main results](../MAIN_RESULTS.md) for proof references.
4. **Return to the example.** Include a counterexample or limiting case, an exercise solved by hand and an open-ended investigation. For the dimer, plot the excitation energy and transition weight on separate axes so the reader can see which quantity vanishes.
5. **Supply short mathematical appendices.** Cover spectral perturbation and degeneracy, convex duality and subgradients, graph gauges, Fock-space conventions, response and Fourier conventions, and the distinctions among the limits of temperature, source, volume and mesh size. Add a one-page guide to reading a Lean statement.

**What remains for the first two drafts.** In LB11 extend the comparison of interaction prescriptions to ensemble exchange and multiplets. In LB24 extend the one-channel calculation to a trimer. The [current manuscript](../../book/lattice-dft.pdf) works through both dimer experiments, including the distinction between the energy of an excitation and the weight of its spectral line.
