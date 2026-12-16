# Lattice DFT manuscript

[Open the PDF](lattice-dft.pdf). Thirty-three draft chapters follow the numbering in
the [book outline](../docs/proposals/lattice-book-2026-12.md).

* [Chapter 1](chapters/one.tex) reconstructs the potential on finite graphs. It ends with a frustrated triangle and a ring carrying a persistent current.
* [Chapter 2](chapters/two.tex) follows two particles on a chain, a triangle, a square and a star. It derives the exchange sign, the exact triangle functional and the six-state Hubbard dimer.
* [Chapter 3](chapters/three.tex) derives the partial trace, the Pauli bounds and the energy from reduced matrices. It finds all possible interaction energies at a prescribed complex one-body matrix for pure and mixed dimer singlets.
* [Chapter 4](chapters/four.tex) follows three fermions on six sites. It derives the exchange hole and the pair constraints, then shows exactly which constraints raise the minimum energy and why.
* [Chapter 5](chapters/five.tex) derives the two variational principles from the six-site system and a hopping dimer. A two-spin calculation shows exactly how much an ensemble can lower the energy at fixed measurements.
* [Chapter 6](chapters/six.tex) finds every potential giving a measured density on the square. It tests which changes of hopping restore uniqueness and explains why exceptional densities and exceptional potentials have different dimension bounds.
* [Chapter 7](chapters/seven.tex) compares real and complex pure states and ensembles on the square, triangle, a four-site model with complex hopping and the cuboctahedron. It derives a bound on the potential spread and tests when a finite field can keep a site empty or full.
* [Chapter 8](chapters/eight.tex) finds the cost of insisting on a real pure state on the triangle and recovers all supporting fields. Two disconnected dimers show how fixing only the mean particle number can reverse the direction of charge transfer.
* [Chapter 9](chapters/nine.tex) explains fractional occupations on the cuboctahedron, reconstructs the interacting and Kohn–Sham biases of two dots and calculates the range of potentials compatible with a measurement of finite accuracy.
* [Chapter 10](chapters/ten.tex) calculates the correlation energy from pair probabilities and from charge fluctuations. Two bond approximations show why getting the energy right at balance does not guarantee a stable or convex functional.
* [Chapter 11](chapters/eleven.tex) compares spin, orbital, charge and singlet gaps. Separated sites show how a vanishingly small occupation can determine a finite orbital splitting.
* [Chapter 12](chapters/ensemble.tex) covers ensemble DFT, the fixed-density derivative, the atomic limit and ghost interactions.
* [Chapter 13](chapters/thirteen.tex) explains how a self-consistent calculation can alternate between two densities at exactly the same energy. It derives the mixing threshold, proves separate convergence of even and odd Roothaan iterates, and distinguishes cooling from regularized Kohn–Sham descent.
* [Chapter 14](chapters/fourteen.tex) reconstructs the local spin matrix and compares pure and mixed ground states at a level crossing. It connects the undamped charge oscillation of Chapter 13 to the optimal spin distortion and tests which pairs of spins a prescribed hopping can support.
* [Chapter 15](chapters/fifteen.tex) recovers fluxes from phases on a graph, derives the two possible field assignments on a ring and constructs both for a triangle with equal hopping magnitudes. It then compares preferred fluxes on a square, a ladder and a five-site graph.
* [Chapter 16](chapters/sixteen.tex) compares one electron per dimer with one electron on average. It reconstructs the thermal potentials, explains entropy selection, and returns to the square to show how the limiting occupations depend on the approach to a level crossing.
* [Chapter 17](chapters/seventeen.tex) reconstructs the voltage and oscillator source from the electronic imbalance and the displacement. It compares a vibration with a photon, tests number cutoffs, derives the two visible lines at the first cutoff and follows slow nuclear motion on a finite grid.
* [Chapter 18](chapters/eighteen.tex) follows an ordered pair from a four-site experiment to a macroscopic occupation. It compares field removal, volume growth and cooling, varies the cost of changing particle number, and derives the quasiaverage of a repulsive Bose mode.
* [Chapter 19](chapters/nineteen.tex) tests whether a quadratic superconductor can reproduce two site charges and the pair amplitudes. Replacing four measured zeros by four unknowns changes the answer. A staggered source then separates a simple ground state, a ground ensemble and a thermal fit.
* [Chapter 20](chapters/twenty.tex) asks where the remaining bosons are when the measured density is larger than the squared amplitude. It compares displacement and squeezing at fixed hopping, then follows physical and auxiliary sources as a cubic lattice grows.
* [Chapter 21](chapters/twentyone.tex) identifies the electronic states that correspond to hard-core bosons and derives the probability of finding an attractive pair apart. It compares three thermal fits to the same occupation and complex amplitude.
* [Chapter 22](chapters/twentytwo.tex) uses the asymmetric dimer to check the spectral sum rule. On the square it compares linear density response with a hopping probe, a finite potential step and the one-electron resolvent.
* [Chapter 23](chapters/twentythree.tex) starts with a prescribed oscillation, derives speed bounds across cuts and tests them on two trees. It follows the force equation through existence, loss of regularity, the square counterexample and ensemble Kohn–Sham dynamics.
* [Chapter 24](chapters/twentyfour.tex) compares two ways to prescribe the motion of the charge. It solves the geometric inverse on the square, constructs regular determinants, follows a singlet through an empty site and bounds the inverse in a periodic box.
* [Chapter 25](chapters/response.tex) covers double excitations, the exact scalar kernel, memory, initial states and double occupation.
* [Chapter 26](chapters/twentysix.tex) follows two Rice–Mele pumps with identical density histories. It calculates the band winding and the finite-speed current separately and shows how many additional currents one needs on a graph.
* [Chapter 27](chapters/twentyseven.tex) starts from the pair search, tests pure-state occupations in six and seven orbitals and reconstructs one-body fields. It compares the exact dimer inverse with the spin-restricted Müller approximation.
* [Chapter 28](chapters/twentyeight.tex) compares spin projection, perturbation theory and coupled cluster, then finds where a calculation on two separated molecules loses the whole binding energy.
* [Chapter 29](chapters/twentynine.tex) follows an electron through the addition and removal spectrum, reconstructs the local field and derives the equation for a matching static potential.
* [Chapter 30](chapters/thirty.tex) derives magnetic exchange on a finite cluster and explains how a charge plateau, a singlet and a large magnetic response can coexist.
* [Chapter 31](chapters/thirtyone.tex) constructs an exact bath for a determinant and proves why a single site can require one bath orbital for its occupied matrix and three for its spectrum.
* [Chapter 32](chapters/thirtytwo.tex) compares the energy per site, an end occupation and the response to the longest wave as a sample grows.
* [Chapter 33](chapters/thirtythree.tex) takes the mesh spacing to zero at fixed length, then asks what two fragment charges reveal about the Kohn–Sham barrier in a stretched bond.
* [Further reading](chapters/notes.tex) groups the sources by subject. Cite an entry with `\citetext{key}` and define it once with `\paper{key}{citation}{reading note}`. The entry numbers and links update on compilation.
* The [guide](chapters/guide.tex) works through a Lean statement with the notation of Chapter 12.

Chapter 25 uses half the occupation difference for both the perturbation
and the measurement. Chapters 16 and 17 pair the full difference with half
the site-energy splitting. For the same system the numerical response
in the full-difference convention is four times as large and the
corresponding kernel is one quarter as large.

## Reading the proofs

When a chapter needs a new Lean result, pause manuscript writing. State
the result in the blueprint, follow the repository's statement review
process, and prove and check it in Lean. Resume the prose once the proof
passes and link the claim to its checked declaration.

Select **Lean ↗** in the right margin to see the corresponding theorem
in the PDF. Each entry explains the notation and gives the repository
path and line where the proof starts. **Back to page** returns to the
claim. Both directions work offline.

The build runs [statements.py](statements.py) with Python 3 to extract
the current theorem headers and line numbers. To link another result,
put `\lean{theorem_name}` on the relevant line and add a matching
`\statement{path/to/Module}{theorem_name}{Title}{Explanation}` in
[chapters/lean.tex](chapters/lean.tex). Use the file path without
the `.lean` extension. Each marker has one return destination.
For two declarations with the same name, give one a distinct link key.
For example, the entry starting with
`\statement{DFT/Lattice/Bridge/DimerLimit/Outer}{correction}[outerCorrection]`
uses `\lean{outerCorrection}` in Chapter 9. The header retains the Lean name.

## Building the manuscript

Run `bash book/build.sh` from the repository root to typeset the 188
figures and the manuscript with Tectonic. Use `bash book/build.sh -C`
to work offline with a populated TeX cache. The sampled coordinates live in
[figures/curves.tex](figures/curves.tex). To recalculate them, run
`python3 book/figures.py` with NumPy installed before building.

## Page layout and figures

Start each chapter on a new page. Sections, reading notes and groups of
Lean statements flow continuously. Use `\leaf{key}{title}` for a bookmarked
section and `\topic{title}` for a shorter heading. Use `\fig{name}{caption}`
to keep a plate with its caption. Check the page turns after a build.

[style.tex](figures/style.tex) sets the physical dimensions, type and
line weights. Draw at the final text width of 134 mm. Use the same symbols
as in the adjacent equations. Label curves directly. Reserve guide lines
for values the reader needs to pick out. Check each page at print size
and in grayscale.

| Figure | What to look for | Mathematical source |
| --- | --- | --- |
| [1.1](figures/crossing.pdf) | The slope of the energy curve gives half the occupation difference. | [Two-site calculation](chapters/one.tex) |
| [1.2](figures/networks.pdf) | The potential for uniform density counts the neighbours of each site in the zero-energy gauge. | [Graph inverse](../DFT/Lattice/KohnSham/Pinning/Graph.lean) |
| [1.3](figures/flux.pdf) | At the crossing, two plane waves have identical occupations and opposite currents. | [Flux crossing](../QM/Finite/Flux/Crossing.lean) |
| [2.1](figures/pairs.pdf) | Two particles on four sites have six configurations. | [Configuration basis](../QM/ManyBody/Configurations.lean) and the permitted hops in [Chapter 2](chapters/two.tex) |
| [2.2](figures/holes.pdf) | Three complex amplitudes close into a triangle. Real ground states give the circumference of the disk. | [Derivation of the disk](chapters/two.tex) and [real states near the centre](../DFT/Lattice/Degeneracy/Triangle.lean) |
| [2.3](figures/twist.pdf) | The two ground energies on the square differ by half a period in flux. | [Boundary sign](../DFT/Lattice/Bridge/HardCore/Ring.lean) and [plane waves](../QM/Finite/Flux/Mode.lean) |
| [2.4](figures/swap.pdf) | Six hops exchange the two particles on a tree. Three hops have a negative exchange sign. | [Hopping signs](../DFT/Lattice/Bridge/HardCore/Sign.lean) and the cycle in [Chapter 2](chapters/two.tex) |
| [3.1](figures/joint.pdf) | Two preparations have the same row totals and different pair probabilities. | [Partial trace](../QM/Finite/Schmidt.lean) |
| [3.2](figures/conjugates.pdf) | The measured coherence is the midpoint between two coherences. | [Conjugate singlets](../DFT/Lattice/Bridge/Natural/Conjugates.lean) |
| [3.3](figures/allowed.pdf) | A horizontal line gives both intervals at a specified one-spin matrix. | [Full range of double occupation](../DFT/Lattice/Bridge/Natural/FullRange.lean) |
| [4.1](figures/sixsites.pdf) | The conditional occupations add to two even for a table that no state can produce. | [Six-mode example](../QM/ManyBody/PairDensity/Six.lean) |
| [4.2](figures/groupbound.pdf) | At mean population $3/2$, the variance cannot vanish for an integer particle count. | [Energy bounds](../QM/ManyBody/PairDensity/Bounds.lean) |
| [5.1](figures/ruler.pdf) | The slope determines the field. Read the staircase in either direction, including the vertical segments. | [Population and bias](../QM/ManyBody/PairDensity/Tilt.lean) |
| [5.2](figures/tangent.pdf) | The two red lines give the same occupation and bias in different coordinates. | [Dimer ellipse](../DFT/Scope/Geometry.lean) and [Chapter 1](chapters/one.tex) |
| [5.3](figures/separation.pdf) | The nearest allowed point usually has a different density from the point we are trying to separate. | [Separation and duality](../DFT/Scope/Duality.lean) |
| [6.1](figures/supportsquare.pdf) | The four site occupations come from a wavefunction with two missing configurations. | [The square](../DFT/Lattice/Bridge/Square.lean) |
| [6.2](figures/squarelevels.pdf) | Two level crossings give the endpoints of the interval of potentials. | [Complete interval](../DFT/Lattice/Bridge/SquareCooling/Segment.lean) |
| [6.3](figures/bondcircle.pdf) | Changing two opposite bonds together moves the crossings along a circle. | [Hopping and uniqueness](../DFT/Lattice/Bridge/SquareUniqueness.lean) |
| [7.1](figures/crossdens.pdf) | Measurements on the square map a circle of real ground states to the boundary of an ellipse. | [The crossing](../DFT/Lattice/Bridge/SquareCooling/Endpoint.lean) |
| [7.2](figures/cuboverts.pdf) | Pairs of opposite vertices measure the same combination of ground-space matrix elements. | [Cuboctahedron](../DFT/Lattice/Degeneracy/Cuboctahedron.lean) |
| [7.3](figures/fieldedge.pdf) | The open chain needs a diverging field. A closing bond permits a finite crossing. | [Chain](../DFT/Lattice/KohnSham/Pinning/Chain.lean) and [triangle](../DFT/Lattice/KohnSham/Pinning/Dark.lean) |
| [8.1](figures/trianglecost.pdf) | The real pure and ensemble energies separate inside the zero-field region. The right panel gives every supporting field. | [Triangle search](../DFT/Lattice/Degeneracy/TriangleSearch.lean) |
| [8.2](figures/exchangefield.pdf) | When the two intervals of chemical potentials just touch, one side of the transfer energy becomes flat. | [Transfer slopes](../DFT/Lattice/KohnSham/Transfer/Slopes.lean) |
| [8.3](figures/oddsectors.pdf) | For attraction the line joining two even particle numbers passes below the odd sector between them. | [Dimer energies](../DFT/Lattice/Bridge/Fractional/Hull.lean) |
| [9.1](figures/shellfill.pdf) | One electron fills a threefold level. The equal mixture restores the uniform density on the cuboctahedron. | [Cuboctahedron](../DFT/Lattice/Degeneracy/Cuboctahedron.lean) |
| [9.2](figures/biasrange.pdf) | A single interval of measured occupations gives very different ranges of interacting and auxiliary biases. | [Exact bias intervals](../DFT/Lattice/Bridge/DimerLimit/Selection.lean) |
| [9.3](figures/dotscale.pdf) | Multiplying the imbalance by $(U/t)^2$ resolves the bias interval at dissociation. | [Scaling law](../DFT/Lattice/Bridge/DimerLimit/Plateau.lean) |
| [10.1](figures/pairpath.pdf) | The bias varies as the repulsion increases to keep the occupations fixed. Only the balanced dimer can lose all its pairs. | [Fixed density](../DFT/Lattice/Bridge/Coupling/Path.lean) and [strong coupling](../DFT/Lattice/Bridge/Coupling/Strong.lean) |
| [10.2](figures/pairareas.pdf) | The two shaded areas give the correlation energy in magnitude and the kinetic cost. The two spectra give the pair probabilities at the endpoints. | [Coupling integral](../DFT/Lattice/Bridge/Coupling/Integral.lean) and [integrated response](../DFT/Lattice/Bridge/Coupling/Response.lean) |
| [10.3](figures/bondtests.pdf) | One approximation lowers the energy away from balance. The second keeps the exact minimum but violates convexity. | [False instability](../DFT/Lattice/Bridge/Coupling/Instability.lean) and [variational trial](../DFT/Lattice/Bridge/Coupling/Frozen.lean) |
| [11.1](figures/fourcosts.pdf) | The four arrows compare changing spin, changing orbital, transferring charge and exciting a singlet at $U=3t$. | [Sector energies](../DFT/Lattice/Bridge/Fractional/Sectors.lean) and [excitation gaps](../DFT/Lattice/Bridge/Ensemble/Gaps.lean) |
| [11.2](figures/spinplanes.pdf) | Changing the sign of the interaction turns the crease from constant charge to constant spin. | [One site](../DFT/Lattice/Bridge/Fractional/Atom.lean) |
| [11.3](figures/fragmentcuts.pdf) | Two separated sites can have the same charge gap and different spin costs. | [Charge and spin slopes](../DFT/Lattice/Bridge/Fractional/Slopes.lean) |
| [11.4](figures/selectedgap.pdf) | The curves come from diagonalizing the singlet Hamiltonian at fixed bias. The dashed lines show the limits as the hopping vanishes. | [Selected charge and orbital splitting](../DFT/Lattice/Bridge/DimerLimit/Separation.lean) |
| [12.1](figures/gaps.pdf) | The two marked points at $U=3t$ give the lengths of the arrows. | [Singlet levels](../DFT/Lattice/Bridge/Ensemble/Symmetric.lean) |
| [12.2](figures/atomic.pdf) | The central plateau ends where the second lower bound takes over. | [Atomic search](../DFT/Lattice/Bridge/Ensemble/AtomicSearch.lean) |
| [13.1](figures/scftrace.pdf) | The energy appears to settle while the two subsequences of densities move apart. | [The cold cycle](../DFT/Lattice/Bridge/Mixing/Threshold.lean) |
| [13.2](figures/scfmap.pdf) | The intersections with the negative diagonal give the alternating pair. Its magnitude vanishes at the mixing threshold. | [The positive radius](../DFT/Lattice/Bridge/Mixing/Cycle.lean) |
| [13.3](figures/scfpairs.pdf) | Plotting each even input against the following odd one distinguishes a common limit from two different limits. | [Scalar limits](../DFT/Lattice/Bridge/Mixing/Orbit.lean) and [the general Roothaan theorem](../QM/ManyBody/SCF/RoothaanProjection.lean) |
| [13.4](figures/scfcooling.pdf) | Cooling initially reduces the imbalance below ten to the power minus eight. The oscillation returns as the regularization vanishes. | [Removing the two modifications](../DFT/Lattice/Bridge/Mixing/Cooling.lean) |
| [13.5](figures/scfvertex.pdf) | The minimum of a quadratic upper bound determines the next step. | [Descent estimate](../ForMathlib/Analysis/Convex/Iteration.lean) |
| [14.1](figures/spinbound.pdf) | Electron and hole bounds limit the local magnetization. The three sites use different spin axes. | [Local spin matrices](../DFT/Lattice/RDMFT/LocalSpin.lean) |
| [14.2](figures/spinplateau.pdf) | The first spin flip occurs at a crossing of two sector energies. | [Crossing conditions](../DFT/Lattice/Bridge/Magnetization/Minimum.lean) |
| [14.3](figures/spindiamond.pdf) | Each staggered field gives two segments of spin measurements. | [Field reconstruction](../DFT/Lattice/Bridge/Magnetization/Diamond.lean) |
| [14.4](figures/spindisk.pdf) | Two pure states on a diameter give every mixture along it. | [Spin coherence](../DFT/Lattice/Bridge/Magnetization/Disk.lean) |
| [14.5](figures/spintransport.pdf) | A spin rotation on the bond exchanges the allowed and forbidden pairs. | [Spin transport](../DFT/Lattice/Bridge/Spinor/Rotation.lean) |
| [15.1](figures/treephase.pdf) | The two angles left after fixing a tree gauge measure the two loop fluxes. | [Tree gauge](../QM/Finite/Flux/Tree.lean) |
| [15.2](figures/fluxinverse.pdf) | At the crossing a mixture can carry the same current as a single wave at a different flux. | [One-sided currents](../QM/Finite/Flux/Crossing.lean) |
| [15.3](figures/bondphase.pdf) | A known current and magnitude can leave a choice of two real parts. | [Bond data](../DFT/Lattice/Bridge/Current/Bonds.lean) and [equal hopping](../DFT/Lattice/Bridge/Current/Equal.lean) |
| [15.4](figures/ringcut.pdf) | A trial vector constant on a segment tests the sum of its two boundary weights. | [Segment test](../DFT/Lattice/Bridge/Current/Cut.lean) |
| [15.5](figures/branchregion.pdf) | For fixed absolute weights the triangle can admit zero, one or two simple solutions. | [Two branches](../DFT/Lattice/Bridge/Current/Branches.lean) |
| [15.6](figures/squareflux.pdf) | The preferred flux changes when the second electron of the same spin enters the square. | [Ring levels](../QM/Finite/Flux/Mode.lean) and [energy per spin](../QM/ManyBody/Lattice/FluxPhaseBipartite.lean) |
| [15.7](figures/threepaths.pdf) | Three paths with amplitudes of lengths 3, 4 and 5 cancel for a suitable choice of phases. | [Flux comparison](../QM/ManyBody/Lattice/FluxPhaseBipartite.lean) |
| [16.1](figures/thermalcount.pdf) | Keeping just the one-electron samples recovers the canonical probabilities. | [Two ensembles](../DFT/Lattice/Bridge/ThermalDimer/Charge.lean) |
| [16.2](figures/thermalroot.pdf) | The measured site occupations determine one difference of orbital populations. | [Scalar inversion](../DFT/Lattice/Bridge/ThermalDimer/Scalar.lean) |
| [16.3](figures/thermalresponse.pdf) | Only the bias response remains finite and nonzero on cooling at unit charge. | [Two limiting responses](../DFT/Lattice/Bridge/ThermalDimer/Freezing.lean) |
| [16.4](figures/squarefit.pdf) | The first excitation controls the rate at which the fitted field approaches the midpoint. | [Leading correction](../DFT/Lattice/Bridge/SquareCooling/Leading.lean) |
| [16.5](figures/squarehidden.pdf) | The signal distinguishing interior potentials becomes exponentially small. | [Fixed fields](../DFT/Lattice/Bridge/SquareCooling/Paths.lean) |
| [16.6](figures/squarecross.pdf) | A change of field proportional to temperature sets the ratio of the limiting weights. | [Endpoint mixtures](../DFT/Lattice/Bridge/SquareCooling/Crossover.lean) |
| [17.1](figures/photonshift.pdf) | The exact displacement cost at fixed imbalance is a parabola. | [Constrained search](../DFT/Scope/Photon/Functional.lean) |
| [17.2](figures/photonturn.pdf) | Rotating a pair of trials brings both to the prescribed imbalance at the same angle. | [Rotation](../DFT/Scope/Photon/Rotation.lean) |
| [17.3](figures/photoncut.pdf) | The displacement changes sign after the force residual has already become small. | [Numerical calculation](figures.py) and [convergence hypotheses](../DFT/Scope/Photon/Cutoff.lean) |
| [17.4](figures/polarblocks.pdf) | The interaction preserves parity. Both probes change it. | [Four-state model](../DFT/Lattice/Bridge/Polariton/Model.lean) |
| [17.5](figures/polartransfer.pdf) | At bare resonance each line carries half the electronic oscillator strength. | [Energy-weighted fractions](../DFT/Lattice/Bridge/Polariton/Weight.lean) |
| [17.6](figures/polarzero.pdf) | The electronic response to a voltage vanishes between the poles while the oscillator moves. | [Response matrix](../DFT/Lattice/Bridge/Polariton/Response.lean) |
| [17.7](figures/vibhop.pdf) | Even at the same electronic energy, the overlap of the two electronic orbitals reduces the nuclear hopping. | [Born–Oppenheimer compression](../QM/Finite/BornOppenheimer.lean) |
| [18.1](figures/pairpaths.pdf) | Two ways to remove a pair leave the same final state. | [Staggered pair matrix](../QM/ManyBody/EtaPairing.lean) |
| [18.2](figures/pairangle.pdf) | The phase of a pair amplitude rotates twice as far as the phase of a Bose field. | [Number rotations](../DFT/Lattice/Bridge/Collective/Charge.lean) |
| [18.3](figures/pairladder.pdf) | The source connects adjacent pair numbers and has equally spaced eigenvalues in the collective sector. | [Collective spectrum](../DFT/Lattice/Bridge/Collective/Tower.lean) |
| [18.4](figures/pairwindow.pdf) | A source inversely proportional to size selects a continuum of limiting amplitudes. | [Scaling limit](../DFT/Lattice/Bridge/Collective/Scale.lean) |
| [18.5](figures/pairprice.pdf) | Two number penalties give the same zero-field ground vector and different responses. | [Finite matrices](figures.py), [saturation](../DFT/Lattice/Bridge/Collective/Soft.lean) and [suppression](../DFT/Lattice/Bridge/Collective/Suppression.lean) |
| [18.6](figures/bosepacket.pdf) | A packet with many neighboring numbers has a sharply defined density and a large field amplitude. | [Trial packet](../QM/ManyBody/Bose/Packet.lean) and [order of limits](../QM/ManyBody/Bose/Order.lean) |
| [19.1](figures/scdisk.pdf) | Two almost saturated pair amplitudes miss the bound by the same amount. | [Deficits](../DFT/Lattice/Bridge/PairedSiteDensities.lean) |
| [19.2](figures/scsquare.pdf) | Four amplitudes determine the charges and both local pairs. | [Ground state](../DFT/Lattice/Bridge/PairedSites.lean) |
| [19.3](figures/scarea.pdf) | The deficit is a squared area with a quadratic onset. | [Perturbation calculation](../DFT/Lattice/Bridge/PairingPerturbation.lean) |
| [19.4](figures/sccomplete.pdf) | Free intersite entries admit a completion. Free spin allows a second region. | [Local completion](../DFT/Lattice/Bridge/Onsite/Recovery.lean) and [free spin](../DFT/Lattice/Bridge/Onsite/Unrestricted.lean) |
| [19.5](figures/scstep.pdf) | The fitted staggered source tends to the same crossing for different measured amplitudes. | [Exact inverse](../DFT/Lattice/Bridge/Staggered/Source.lean) |
| [19.6](figures/scweights.pdf) | Two ground ensembles with the same measurements give different parity probabilities. | [Cooling selection](../DFT/Lattice/Bridge/Staggered/Selection.lean) |
| [19.7](figures/scstatic.pdf) | A lower paired minimum coexists with a locally stable normal solution. | [Static approximation](../DFT/Lattice/Bridge/Staggered/Metastability.lean) |
| [20.1](figures/boseladder.pdf) | One unit of depletion can come from a thermal mixture or a squeezed vacuum. | [Squeezing](../DFT/Lattice/Bridge/BoseSqueezing.lean) |
| [20.2](figures/bosetangent.pdf) | Two tangents control the diagonal inverse. | [Spectral inversion](../ForMathlib/Analysis/Matrix/DiagonalInverse.lean) |
| [20.3](figures/bosecurves.pdf) | Thermal and squeezed modes have different stability thresholds. | [Uniform pairing](../DFT/Lattice/Bridge/BoseLattice/UniformPair.lean) |
| [20.4](figures/bosecancelgraph.pdf) | Fluctuations cancel at an undepleted site. | [Local cancellation](../DFT/Lattice/Bridge/BoseLattice/Neighbours.lean) |
| [20.5](figures/bosemag.pdf) | Magnetic hopping limits uniform depletion for a fixed pair field. | [Four-site range](../DFT/Lattice/Bridge/BoseLattice/FluxRange.lean) |
| [20.6](figures/bosecloudplot.pdf) | The thermal density saturates after volume growth. | [Cubic limit](../DFT/Lattice/Bridge/BoseCubic/Limit.lean) and [numerical quadrature](figures.py) |
| [21.1](figures/hcsite.pdf) | One pair fills the orbital. | [Pair operators](../DFT/Lattice/Bridge/HardCore/Operators.lean) |
| [21.2](figures/hcsigns.pdf) | Sorting the up and down electrons supplies a phase. | [Embedding](../DFT/Lattice/Bridge/HardCore/Embedding.lean) |
| [21.3](figures/hcballplot.pdf) | The hard-core ball fits inside the ordinary Bose domain. | [Ensemble domain](../DFT/Lattice/Bridge/HardCore/Domain.lean) |
| [21.4](figures/hcroute.pdf) | A pair moves via a separated singlet. | [Two low singlets](../DFT/Lattice/Bridge/HardCore/Dressed.lean) |
| [21.5](figures/hcaccuracy.pdf) | Pair hopping and the probability of separation have different scales. | [Strong attraction](../DFT/Lattice/Bridge/HardCore/StrongCoupling.lean) |
| [21.6](figures/hcladders.pdf) | Three spectra give the same site data. | [Thermal comparison](../DFT/Lattice/Bridge/HardCore/Three.lean) |
| [22.1](figures/specpulseplot.pdf) | The derivative of a step response gives the impulse response. | [Kubo formula](../QM/Finite/Kubo.lean) |
| [22.2](figures/specweights.pdf) | Detailed balance fixes the ratio of upward and downward weights. | [Fluctuation and dissipation](../QM/Finite/FluctuationDissipation.lean) |
| [22.3](figures/speccut.pdf) | A density step selects the bonds crossing a cut. | [Force quadratic form](../DFT/Lattice/TDDFT/ForceBalance.lean) |
| [22.4](figures/specsites.pdf) | The fifth derivative measures the magnitude of the field. | [Square moments](../DFT/Lattice/Bridge/Spectroscopy/Square.lean) |
| [22.5](figures/specflipplot.pdf) | The exchange fixes the four occupied configurations. | [Signed exchange](../DFT/Lattice/Bridge/Spectroscopy/Sign.lean) |
| [22.6](figures/spechops.pdf) | The extra hopping probe reveals the sign. | [Hopping](../DFT/Lattice/Bridge/Spectroscopy/Hopping.lean) |
| [22.7](figures/specsteps.pdf) | The local quench distinguishes opposite fields. | [Derivative difference](../DFT/Lattice/Bridge/Spectroscopy/Difference.lean) and [time evolution](figures.py) |
| [23.1](figures/tdcircle.pdf) | Two phases can give the same current. | [Bond and flow](../DFT/Lattice/TDDFT/Dimer.lean) |
| [23.2](figures/tdwave.pdf) | A sinusoidal occupation can require a rapidly varying bias. | [Dimer inverse](../DFT/Lattice/TDDFT/Dimer.lean) and [curves](figures.py) |
| [23.3](figures/tdrabiwalk.pdf) | The free Rabi oscillation stays on the speed limit. | [Rabi solution](../DFT/Lattice/TDDFT/Dimer.lean) |
| [23.4](figures/tdbridge.pdf) | One weak link limits transport between two regions. | [Boundary current](../DFT/Lattice/TDDFT/ChargeCut.lean) |
| [23.5](figures/tdnode.pdf) | Equal occupations at the ends can hide a phase obstruction. | [Empty middle site](../DFT/Lattice/TDDFT/ChargeCut.lean) |
| [23.6](figures/tdinitialplot.pdf) | Both initial conditions are needed to recover the target history. | [Local existence](../DFT/Lattice/TDDFT/Existence.lean) |
| [23.7](figures/tdsquareplot.pdf) | The square forbids one acceleration direction. | [Force equation](../DFT/Lattice/TDDFT/Prop9General.lean) |
| [23.8](figures/tdcopies.pdf) | Every ensemble member sees the same field. | [Ensemble evolution](../DFT/Lattice/TDDFT/Ensemble.lean) |
| [24.1](figures/georadial.pdf) | Free and constrained motion of two amplitudes. | [The dimer](../DFT/Lattice/TDDFT/Geometric/Square.lean) |
| [24.2](figures/geoplane.pdf) | The closest compatible velocity. | [Projection](../DFT/Lattice/TDDFT/Geometric/Projection.lean) |
| [24.3](figures/geopairs.pdf) | Pair probabilities at fixed occupations. | [The square](../DFT/Lattice/TDDFT/Geometric/Square.lean) |
| [24.4](figures/geogain.pdf) | Rate dependence of the multiplier. | [Square inverse](../DFT/Lattice/TDDFT/Geometric/SquareInverse.lean) |
| [24.5](figures/geographplot.pdf) | Two different projector graphs on the same chain. | [Laplacian](../DFT/Lattice/TDDFT/Geometric/Laplacian.lean) |
| [24.6](figures/geosphereplot.pdf) | The circle of directions at fixed height. | [Branches](../DFT/Lattice/TDDFT/Geometric/Branches.lean) |
| [24.7](figures/geodepart.pdf) | Two ways to leave an empty site. | [Continuation](../DFT/Lattice/TDDFT/Geometric/Continuation.lean) |
| [24.8](figures/geotransfer.pdf) | A Fourier transfer with only one contribution. | [Momentum bound](../DFT/Continuum/Torus/TimeDependent/Density/Geometric/Gap.lean) |
| [25.1](figures/dark.pdf) | The bias scale is identical in the two panels. Only the weight vanishes at zero bias. | [Spectral weight](../DFT/Lattice/Bridge/Ensemble/Intensity.lean) |
| [25.2](figures/history.pdf) | The two displacements cancel at switch-off. | [Driven oscillators](../DFT/Lattice/Bridge/Memory/Modes.lean) and the finite-pulse calculation in the text |
| [25.3](figures/kick.pdf) | The top and bottom configurations contribute to the probability plotted on the right. | [Double occupation after the pulse](../DFT/Lattice/Bridge/Ensemble/Beat.lean) |
| [26.1](figures/pumpsteps.pdf) | Each pump starts with the same occupied sites. | [Paths](../QM/Finite/Topology/Pump/Leg.lean) |
| [26.2](figures/pumpcircles.pdf) | Two choices of the strong bond. | [SSH model](../QM/Finite/Topology/SSH.lean) |
| [26.3](figures/pumpreturn.pdf) | Projection after a momentum shift. | [Wannier transport](../QM/Finite/Topology/WannierCentre.lean) |
| [26.4](figures/pumploops.pdf) | Two orientations and a retraced path. | [Gap](../QM/Finite/Topology/Pump/Leg.lean) |
| [26.5](figures/pumpchord.pdf) | A continuous phase on four cells. | [Berry winding](../QM/Finite/Topology/Pump/Winding.lean) |
| [26.6](figures/pumpmeshplot.pdf) | The four-slice calculation. | [Chern number](../QM/Finite/Topology/Pump/Chern.lean) |
| [26.7](figures/pumpchargesplot.pdf) | Transport at finite driving speed. | [Charge](../QM/Finite/Topology/Pump/Charge.lean) |
| [26.8](figures/pumpcamerafig.pdf) | One density history and two different counters. | [Reflection](../QM/Finite/Topology/Pump/Cycle.lean) |
| [26.9](figures/pumptreeplot.pdf) | Two loops sharing a bond. | [Currents on a graph](../QM/Finite/Topology/Pump/Graph.lean) |
| [27.1](figures/rdmfibres.pdf) | Minimizing at fixed contraction. | [Ensemble domain](../DFT/Lattice/RDMFT/Scope.lean) |
| [27.2](figures/rdmtriangle.pdf) | A slice of the three-fermion polytope. | [Borland–Dennis](../QM/ManyBody/Klyachko/BorlandDennis.lean) |
| [27.3](figures/rdmcountplot.pdf) | Counting independent symmetric perturbations. | [Dimension test](../DFT/Lattice/RDMFT/Counting.lean) |
| [27.4](figures/rdmdiskplot.pdf) | The two flat regions and the rim. | [Thresholds](../DFT/Lattice/Bridge/Natural/Flat.lean) |
| [27.5](figures/rdmfieldplot.pdf) | Hopping and coherence on the balanced diameter. | [Inverse](../DFT/Lattice/Bridge/Natural/Inverse.lean) |
| [27.6](figures/rdmsections.pdf) | Pure, ensemble and Müller energies. | [Comparison](../DFT/Lattice/Bridge/Natural/Comparison.lean) |
| [27.7](figures/rdmcharge.pdf) | The charge response at zero hopping. | [Transfer](../DFT/Lattice/Bridge/Natural/Transfer.lean) |
| [28.1](figures/wfproductplot.pdf) | Two independent pairs | [The product state](../DFT/Lattice/Bridge/SpinBreaking/Product.lean) |
| [28.2](figures/wfspinplot.pdf) | Double occupation and total spin | [The minimizing determinant](../DFT/Lattice/Bridge/SpinBreaking/Minimum.lean) |
| [28.3](figures/wfprojectplot.pdf) | Two orders of optimization | [Singlet projection](../DFT/Lattice/Bridge/SpinBreaking/Projection.lean) |
| [28.4](figures/wfseparateplot.pdf) | Dissociation and the projection error | [The sixth-order error](../DFT/Lattice/Bridge/SpinBreaking/ProjectedError.lean) |
| [28.5](figures/wfmpplot.pdf) | Two limits of the pair correction | [The denominator](../DFT/Lattice/Bridge/SpinBreaking/Perturbation.lean) |
| [28.6](figures/wfclusterplot.pdf) | Simultaneous substitutions | [Cluster expansion](../QM/ManyBody/Wavefunction/Exponential.lean) |
| [28.7](figures/wfcountsplot.pdf) | The 70 determinants | [Doubles truncation](../QM/ManyBody/Wavefunction/TwoDimerCID.lean) |
| [28.8](figures/wfcrossplot.pdf) | The crossing at eight hoppings | [Full doubles minimum](../QM/ManyBody/Wavefunction/CIDCrossing.lean) |
| [29.1](figures/gfsectors.pdf) | One electron more or less | [Dimer amplitudes](../QM/Green/HubbardDimer.lean) |
| [29.2](figures/gfwidth.pdf) | Broadening two spectral lines | [Spectral weights](../QM/Green/Lehmann.lean) |
| [29.3](figures/gfhistories.pdf) | Four operators in two time orders | [Pair propagator](../QM/Green/TwoParticle.lean) |
| [29.4](figures/gflines.pdf) | Redistributing the orbital weights | [Exact dimer spectrum](../QM/Green/HubbardDimer.lean) |
| [29.5](figures/gfsigns.pdf) | Moving the chemical potential | [Green function zeros](../DFT/Lattice/Bridge/Propagator/Signs.lean) |
| [29.6](figures/gfgaps.pdf) | Charged and neutral spectra | [Comparison of gaps](../DFT/Lattice/Bridge/Propagator/Cancellation.lean) |
| [29.7](figures/gfambiguous.pdf) | The ambiguous zero-energy line | [Two selected ground states](../QM/Green/GroundEdge/SelectedGround.lean) |
| [29.8](figures/gfstrength.pdf) | Varying a self-energy residue | [Screening model](../DFT/Lattice/Bridge/Propagator/Screen.lean) |
| [29.9](figures/gfsample.pdf) | Information lost by pairing | [Unpaired sample](../DFT/Lattice/Bridge/Propagator/Imaginary.lean) |
| [29.10](figures/gfbranches.pdf) | Two sources for one propagator | [Grassmann integral](../QM/Green/FermionicQuartic.lean) |
| [30.1](figures/exdimer.pdf) | Interference of two hopping amplitudes | [Spin gap](../DFT/Lattice/Bridge/SpinBreaking/SpinGap.lean) |
| [30.2](figures/expaths.pdf) | Which hop restores the charges? | [Reverse bond](../QM/ManyBody/Lattice/Exchange/Selection.lean) |
| [30.3](figures/exboundsplot.pdf) | Bracketing the ground energy | [Exchange estimates](../QM/ManyBody/Lattice/Exchange/Energy.lean) |
| [30.4](figures/explateauplot.pdf) | Chemical potential at half filling | [Uniform lower bound on the width](../QM/ManyBody/Lattice/Exchange/Plateau.lean) |
| [30.5](figures/excolors.pdf) | Counting the colors | [Lieb's theorem](../QM/ManyBody/Lattice/Lieb.lean) |
| [30.6](figures/exmoment.pdf) | Two scales for the staggered field | [Scaled response](../DFT/Lattice/Bridge/SpinBreaking/FieldScale.lean) |
| [30.7](figures/exvacancy.pdf) | The moving vacancy | [Nagaoka's theorem](../QM/ManyBody/Lattice/Nagaoka.lean) |
| [30.8](figures/exshells.pdf) | Rotating a neighborhood | [Harmonic shells](../QM/ManyBody/Lattice/MerminWagner.lean) |
| [31.1](figures/bathquestion.pdf) | Two jobs for a bath | [Dynamical minimum](../DFT/Lattice/Bridge/Embedding/Hybridization.lean) |
| [31.2](figures/bathmode.pdf) | A single occupied column | [Partner norms](../QM/Finite/Embedding/Cut.lean) |
| [31.3](figures/bathsplit.pdf) | Fragment, bath and occupied core | [Projector reconstruction](../QM/Finite/Embedding/Split.lean) |
| [31.4](figures/bathchainplot.pdf) | Coherence between distant sites | [Four-site projector](../DFT/Lattice/Bridge/Embedding/Chain.lean) |
| [31.5](figures/bathrankplot.pdf) | Bath rank at disconnection | [Coupling singular values](../DFT/Lattice/Bridge/Embedding/Fragment.lean) |
| [31.6](figures/bathpoles.pdf) | Three zeros of a local propagator | [Necessary energies and exact weights](../DFT/Lattice/Bridge/Embedding/Hybridization.lean) |
| [31.7](figures/bathprobes.pdf) | Three frequency measurements | [Recovery of all three hoppings](../DFT/Lattice/Bridge/Embedding/Samples.lean) |
| [31.8](figures/bathduality.pdf) | Reversing the centered interaction | [Transport of spin probes](../DFT/Lattice/Bridge/Embedding/Duality.lean) |
| [31.9](figures/bathprob.pdf) | Measuring double occupation | [Strict inequalities](../DFT/Lattice/Bridge/Embedding/Correlation.lean) |
| [32.1](figures/volmesh.pdf) | Momentum spacing at fixed hopping | [Bloch decomposition](../QM/Finite/Bands/Bloch.lean) |
| [32.2](figures/volwrap.pdf) | Closing bonds | [Energy per site](../QM/ManyBody/Lattice/Boundary/Wrap.lean) |
| [32.3](figures/volwalkplot.pdf) | A walk to the boundary and back | [Powers of local matrices](../QM/Finite/Bands/Boundary/Depth.lean) |
| [32.4](figures/volstepplot.pdf) | Approximating the step | [Local spectral weight](../QM/Finite/Bands/Boundary/SpectralWeight.lean) |
| [32.5](figures/voledgeplot.pdf) | A weak field on the end orbital | [End occupation](../QM/Finite/Bands/Boundary/Edge.lean) |
| [32.6](figures/volsecantplot.pdf) | Thermal slopes and secants | [Fermi function](../QM/Finite/Bands/Response/Fermi.lean) |
| [32.7](figures/volfold.pdf) | Four arcs of a band | [Folding the shift](../QM/Finite/Bands/Response/Shift.lean) |
| [32.8](figures/volprofileplot.pdf) | Cooling a growing metal | [Crossover profile](../QM/Finite/Bands/Response/Crossover.lean) |
| [32.9](figures/voldimerplot.pdf) | A density wave on dimers | [Cell response](../QM/Finite/Bands/Response/DimerBand.lean) |
| [33.1](figures/meshcells.pdf) | Charge and density on two meshes | [Cell averages](../DFT/Continuum/Torus/Grid/Counting.lean) |
| [33.2](figures/meshaltplot.pdf) | A growing field for nearly flat densities | [Alternating potential](../QM/ManyBody/Torus/Ring/Inverse/Instability.lean) |
| [33.3](figures/meshfourier.pdf) | Two representations of one array | [Fourier interpolation](../DFT/Continuum/Torus/Grid/Recovery.lean) |
| [33.4](figures/meshsymbol.pdf) | The kinetic symbol | [Uniform energy control](../DFT/Continuum/Torus/Grid/Kinetic.lean) |
| [33.5](figures/meshsupportplot.pdf) | An approximate supporting line | [Convergence of supported costs](../DFT/Continuum/Torus/Grid/Inverse/Search.lean) |
| [33.6](figures/molbalance.pdf) | Two fragment tails | [Density fractions](../DFT/Continuum/General/Inversion/Dissociation/Tails.lean) |
| [33.7](figures/molpeaks.pdf) | The two maxima | [Barrier width and displacement](../DFT/Continuum/General/Inversion/Dissociation/Peak.lean) |
| [33.8](figures/molhalves.pdf) | Equal charges and different barriers | [Coarse measurement](../DFT/Continuum/General/Inversion/Dissociation/Coarse.lean) |
| [33.9](figures/molmeshplot.pdf) | Resolving the density crossover | [Uniform mesh limit](../DFT/Continuum/General/Inversion/Dissociation/MeshLimit.lean) |
| [33.10](figures/molhydrogen.pdf) | The midpoint of the atomic sum | [Hydrogen inversion](../DFT/Continuum/General/Inversion/Dissociation/Hydrogen.lean) |
| [33.11](figures/molcut.pdf) | A trial state with an empty bond | [Energy and density](../DFT/Continuum/General/Inversion/Dissociation/Trial.lean) |
