# Research roadmap

**Updated 2026-12-15.** Which properties of an interacting system can we recover from its density? Start with the potential and the state, then ask what the density tells us about excitations and response.

🟡 Partly proved · ⬜ Open. Miguel pre-approved statements following this roadmap on 2026-12-15. New directions still need review. See [main results](MAIN_RESULTS.md) for checked declarations and the [formalization log](formalization-log.md) for completed milestones.

<a id="next"></a>
<a id="2-priorities"></a>

## What to do next

The [two-site example](superconductivity.md) gives a unique interacting ground state whose charges and pairing no Bogoliubov vacuum can reproduce. Each site misses the projector condition by $1/225$. [G12](../DFT/Lattice/Bridge/PairingPerturbation.lean) gives the positive quadratic coefficient of this deficit on a continuous paired eigenbranch under explicit nonvanishing assumptions. The [obstruction survives small hopping](../DFT/Lattice/Bridge/PairingStability.lean) even as the target data change. A ground-state ensemble and a positive-temperature reference can both match them.

### Which superconducting densities can a noninteracting system reproduce at zero temperature?

The [SCDFT proposal](proposals/superconductivity-2026-12.md#scdft) fixes the site densities and the full anomalous density. For two nonzero onsite pair amplitudes of unequal magnitude and zero intersite pairing, a [Bogoliubov vacuum](../QM/ManyBody/BogoliubovVacuum.lean) requires $p_i(1-p_i)=|k_i|^2$ on each site, where $p_i=n_i/2$.

[G9](../QM/ManyBody/QuadraticFermions.lean) now derives the vacuum property from simplicity of the quadratic ground level on full Fock space. Conversely, [every compatible projector](../QM/ManyBody/Pairing/ProjectorInverse.lean) is realized by a simple quadratic ground state if the normal field is unrestricted. In G10–G11, turning on the same small hopping in both systems preserves the obstruction and the [existence of a matching ensemble](../DFT/Lattice/Bridge/PairingEnsemble.lean). At zero hopping all 16 auxiliary levels must coincide.

### What changes at positive temperature?

[G13](../DFT/Scope/Thermal.lean) gives exactly the relative interior of the attainable expectation values at each positive temperature for any fixed finite Hamiltonian and Hermitian observables. This includes prescribed hopping with only site fields and pair sources adjustable. With arbitrary hopping the [full matrix inverse](../QM/ManyBody/Pairing/StrictBounds.lean) realizes exactly the particle–hole compatible strict contractions $0<G<I$. At zero hopping the [G11 cooling theorem](../DFT/Lattice/Bridge/PairingThermal.lean) reproduces the two-site data with fields proportional to temperature. Fixed fields cannot even converge to the target data on cooling.

| Proposal | First target | Where it leads |
|---|---|---|
| [G14 ✅ · Griffin’s Bose functional](proposals/superconductivity-2026-12.md#bose) | The [one-mode inverse](../DFT/Lattice/Bridge/BoseMode.lean) realizes exactly positive depletion at positive temperature and zero depletion in the ground state. | A [quadratic pair field](../DFT/Lattice/Bridge/BoseSqueezing.lean) realizes every $n\ge\lvert\Phi\rvert^2$ in a unique ground state up to phase. |
| [G15 ✅ · Cooling at fixed data](proposals/superconductivity-2026-12.md#cooling) | At nonzero hopping [exactly four levels](../DFT/Lattice/Bridge/Cooling/Spectrum.lean) retain weight. The first three excitation energies in thermal units tend to $L,L,2L$ with $L\simeq4.722$. | All [absolute excitations](../DFT/Lattice/Bridge/Cooling/Absolute.lean) tend to $0,\omega,2\omega$ with multiplicities $4,8,4$ and $\omega=12\lvert t\rvert/\sqrt{10}$. The [intersite pair field](../DFT/Lattice/Bridge/Cooling/Sources.lean) survives even at zero intersite pairing. |
| [G16 ✅ · Spontaneous order](proposals/superconductivity-2026-12.md#spontaneous) | In [finite fermion systems](../QM/ManyBody/Pairing/Source.lean) the anomalous matrix vanishes continuously on source removal. For [quadratic radial shells](../DFT/Lattice/Bridge/BoseDispersion.lean) the two orders of limits give zero and coherent density $\max(\rho-\rho_c,0)$. | For a [repulsive mode](../QM/ManyBody/Bose/Order.lean) with occupation cutoff $V^2$, volume first gives amplitude $\sqrt{\mu/2}$. Both [auxiliary fields](../DFT/Lattice/Bridge/BoseInteracting.lean) vanish on source removal. |

<a id="bose-dft"></a>

### Which Bose densities can a noninteracting system reproduce?

For Griffin's variables the depletion is $d_i=n_i-|\Phi_i|^2$. At **positive temperature**, [G17](proposals/superconductivity-2026-12.md#bose-thermal) gives an [exact inverse](../DFT/Lattice/Bridge/BoseLattice/Inverse.lean) for any fixed Hermitian hopping on a finite lattice. A stable displaced ideal gas fits the data exactly when every $d_i>0$. The site potentials and linear sources are unique.

At **zero temperature** the [ground-state inverse](../DFT/Lattice/Bridge/BoseLattice/Pairing.lean) gives two exact ranges at fixed hopping. A linear source alone with a positive normal matrix requires $d_i=0$ everywhere. General symmetric pairing realizes every $d_i\ge0$ with a unique minimizing state up to phase. The [G17 gap](../DFT/Lattice/Bridge/BoseLattice/Cooling.lean) closes linearly in temperature on cooling at fixed positive depletion.

For real symmetric hopping, a **single uniform onsite pair field** $\Delta=-I$ suffices throughout the positive-depletion interior. In the stable class $h>I$, the [exact inverse](../DFT/Lattice/Bridge/BoseLattice/OnsiteRange.lean) gives a unique site potential and linear source for every profile with $d_i>0$ at all sites. The proof covers the full occupation space and arbitrary complex amplitudes.

With **magnetic hopping**, a [four-site example](../DFT/Lattice/Bridge/BoseLattice/FluxRange.lean) has a sharp threshold for uniform depletion. At fixed $\Delta=-I$ a unique ground state up to phase fits exactly for $0<d<1/3$. At $d=1/3$ a degenerate ground vector fits. Above it an [eight-state ensemble](../DFT/Lattice/Bridge/BoseLattice/Flux.lean) fits. Adjusting [one uniform pair strength](../DFT/Lattice/Bridge/BoseLattice/Imaginary.lean) gives a unique ground state for every $d\ge0$ on this lattice.

On the boundary, even adjustable onsite pairing has a [lattice obstruction](../DFT/Lattice/Bridge/BoseLattice/Neighbours.lean). On an equal-hopping square, $d_1=0$ forces $d_2=d_4$ for centered eigenstates on a common invariant domain. The [superconducting example at fixed hopping](proposals/superconductivity-2026-12.md#fixed-hopping) raises a related question about stationarity of an admissible projector.

### What survives in the thermodynamic limit?

For the three-dimensional periodic ideal Bose gas at positive temperature, [G19](proposals/superconductivity-2026-12.md#bose-volume) gives a finite critical density $\rho_c$. At fixed mean density $\rho$, removing the source first gives zero amplitude. Taking the volume limit first gives [coherent density](../DFT/Lattice/Bridge/BoseCubic/Source.lean) $\max(\rho-\rho_c,0)$. The [gap](../DFT/Lattice/Bridge/BoseCubic/Gap.lean) has the same limit along every joint path. It closes precisely for $\rho\ge\rho_c$.

For data from another system, the [inverse gap](../DFT/Lattice/Bridge/BoseCubic/Targets.lean) is governed by the limiting **depletion** $d$. A nonzero amplitude with $0<d<\rho_c$ needs a nonzero limiting auxiliary source. At $d\ge\rho_c$ the gap and auxiliary source vanish for any finite limiting amplitude.

The [G19 repulsive momentum model](proposals/superconductivity-2026-12.md#bose-repulsion) shows that the auxiliary source can survive. Each excited momentum mode admits at most one particle, and the zero mode costs $N_0^2/V$. For a [density interval spanning $\rho_c$](../DFT/Lattice/Bridge/BoseCubic/Repulsive/Densities.lean), taking volume first leaves a **positive auxiliary gap and source** as the physical source vanishes. Removing the source first gives zero amplitude and zero auxiliary source. The interaction is nonlocal in site coordinates.

| Open problem | First target |
|---|---|
| [G18 🟡 · Onsite pairing and degeneracy](proposals/superconductivity-2026-12.md#bose-ground) | Can a single degenerate ground vector match the magnetic ensemble above $1/3$? Test adjustable onsite pairing for nonuniform depletion with flux. Classify boundary profiles. |
| [G19 extension ⬜ · Local repulsion](proposals/superconductivity-2026-12.md#bose-repulsion) | The ideal gas and a repulsive momentum model are proved. Does an auxiliary source survive for a local Bose–Hubbard interaction? |
| [G20 ⬜ · Continuum Bose DFT](proposals/superconductivity-2026-12.md#bose-continuum) | Keep the kinetic operator fixed. Determine which spatial profiles admit local potentials and sources, and whether the lattice inverses converge. |

## Existing proof priorities

<a id="track-n"></a>

### N1 · Undamped self-consistent field iteration

[Roothaan convergence](../QM/ManyBody/SCF/RoothaanProjection.lean) now follows from the uniform occupied–virtual gap alone for the prescribed finite-dimensional iteration. The even and odd subsequences have finite length and converge to a fixed point or a two-cycle. The proof uses [scalar Tarski–Seidenberg projection](../ForMathlib/Analysis/Polynomial/Elimination.lean) and comparison of nearby energy levels. [Numerical analysis plan](proposals/numerical-analysis-2026-12.md)

<a id="track-m"></a>

### F4 🟡 · Recovering a molecule from its density

**Goal.** Extend [Wilson reconstruction for unrestricted ground states](../DFT/Continuum/Coulomb/GroundPositivity.lean) to antisymmetric ground states.

**Next proof.** Show that the density is positive at each nucleus $R_k$. By the [nuclear density criterion](../DFT/Continuum/Coulomb/NuclearDensity.lean), it suffices to find one configuration per nucleus with an electron at $R_k$ and nonzero amplitude. The unrestricted proof [takes the modulus](../DFT/Continuum/Coulomb/GroundModulus.lean), which loses antisymmetry.

<a id="track-f"></a>
<a id="track-b"></a>
<a id="track-h"></a>
<a id="track-k"></a>
<a id="track-g"></a>

### E9 · Two-electron Kohn–Sham inversion

[Inversion and uniqueness](../DFT/Continuum/General/InversionUnique.lean) hold for positive normalized real orbitals with the stated regularity and tails. A [hydrogenic example](../DFT/Continuum/General/InversionCusp.lean) allows the cusp and the Coulomb pole. The general smooth proof assumes a continuous representing potential.

### N3 · Plane-wave cutoff

The [hydrogenic transforms](../QM/Schrodinger/Basis/HydrogenFourier.lean) and [periodic kinetic tail](../QM/Schrodinger/Basis/Cutoff.lean) give a two-sided $K^{-3}$ truncation bound. The general result assumes $\Delta^2 f=c\delta_0+g$ with $c\ne0$ and $g\in L^1$. With a spectral gap and form bounds, the [variational energy error](../QM/Schrodinger/Basis/Variational.lean) has the same rate. For a normalized ground orbital and a [lower-order potential estimate](../QM/Schrodinger/Basis/LeadingError.lean), its ratio to the kinetic tail tends to one.

### P1 · Noncollinear spin DFT

The [spin-density gradient bound](../DFT/Continuum/General/SpinGradient.lean) holds through changes of rank with the sharp factor two. The [countable ensemble theorem](../DFT/Continuum/General/SpinGradientSeries.lean) assumes summable mass and kinetic energy for the weighted orbitals.

### F2 · Lattice-to-continuum limit on the unit ring

The [interacting pure constrained search](../DFT/Continuum/Torus/Grid/Functional.lean) converges in the sense of $\Gamma$-convergence for the strong $L^1$ density topology. The proof covers odd uniform meshes, any fixed particle number and finite spin multiplicity, and nonnegative continuous configuration potentials. [Site interpolation](../DFT/Continuum/Torus/Grid/Recovery.lean) includes every antisymmetric array. The [periodic proposal](proposals/periodic-2026-12.md#interacting-grid) records the conventions and remaining questions.

### F7 · Two-electron strong coupling

The [recovery sequence](../DFT/Continuum/General/Recovery/Smooth.lean) works in any positive dimension for every nonnegative compactly supported $C^2$ density of mass two, including the radial case. Each spinless fermionic trial has exactly the prescribed density. Its interaction approaches the transport cost and its kinetic energy grows sublinearly in the coupling. The [strong-coupling and dilute limits](../DFT/Continuum/General/Recovery/Limit.lean) both equal this cost. [Complementary radii](../DFT/Continuum/General/TransportRadial.lean) give the explicit value $1/R$ when the reflected law is preserved.

## Other open milestones

| Problem | What is proved | What remains |
|---|---|---|
| G7i 🟡 · Easy-axis XXZ ordering | The [inverse temperature for a quarter spin](../QM/ManyBody/Lattice/Order/Scale.lean) has a logarithmic [lower bound](../QM/ManyBody/Lattice/Order/Weak.lean). The [upper bound](../QM/ManyBody/Lattice/Order/Grouped/Threshold.lean) has an extra factor of $1/\Delta$. | Remove that factor to prove $\beta_{1/4}(\Delta)=O(\log(1/\Delta))$ as $\Delta\downarrow0$. |
| B7 ⬜ · Generalized Pauli constraints | The [occupation criterion](proposals/pauli-constraints-2026-12.md) holds through seven orbitals and for at most two particles or holes in any dimension. | For $N\ge3$, $2N\le d$ and $d\ge8$, derive flag incidence from nonzero Schubert coefficients for necessity. Construct vertex polynomials for sufficiency. |

<a id="drafts-awaiting-review"></a>

## Further research directions

<a id="track-e"></a>

### Molecular calculations and error bounds

| Problem | First target | Follow-up |
|---|---|---|
| E7 ✅ · [Relativistic Hamiltonians](proposals/continuum-mean-field-2026-12.md) | [Dirac–Coulomb](../QM/Schrodinger/Dirac/Coupling.lean) is essentially self-adjoint for $4\nu^2<3c^2$, with the free closure domain. | The [formal Pauli reduction](../QM/Schrodinger/Dirac/SchwartzPauli.lean) holds through $1/c^2$ for smooth temperate electrostatic fields. |

### Bulk matter and approximate functionals

| Problem | First target | Follow-up |
|---|---|---|
| E5 ✅ · [Stability and mean-field bounds](proposals/continuum-mean-field-2026-12.md) | The [spinless Lieb–Thirring bound](../QM/ManyBody/LiebThirring/Pauli.lean) has constant $(4V_d)^{-2/d}/4$ in squared Fourier frequencies. The [Lieb–Oxford bound](../QM/ManyBody/LiebOxford/Wavefunction.lean) holds for normalized spinors with constant $9/2$. | The [molecular Thomas–Fermi minimum](../DFT/Continuum/ThomasFermi/Charge.lean) is unique through neutrality. [Teller’s theorem](../DFT/Continuum/ThomasFermi/Teller.lean) gives strict no-binding for every two-fragment split. |
| F6 🟡 · Local-density error bound | For independent neutral cells the [localization cost](../QM/ManyBody/Localization/Cubes.lean) at a square interface is $O(L^2)$ at bounded density. The [classical gas](../QM/ManyBody/UniformGas/Limit.lean) has a strictly negative [shape-independent bulk limit](../QM/ManyBody/UniformGas/Shape.lean) for bounded samples with null boundary and an [exact-density LDA upper bound](../QM/ManyBody/UniformGas/Local.lean) for bounded, integrable profiles of integer mass that are lower semicontinuous a.e. For Lipschitz cube roots the [finite-scale upper error](../QM/ManyBody/UniformGas/TotalError.lean) is explicit relative to a finite reference cube. | Prove the matching lower bound for varying densities, control the reference cube error and include [quantum kinetic energy](https://arxiv.org/abs/1903.04046). |

<a id="track-l"></a>

### Spin, topology and response

| Problem | First target | Follow-up |
|---|---|---|
| J5 ✅ · [Lattice Chern number](proposals/bands-topology-2026-12.md) | For a periodic $C^1$ rank-one projector, the [phase error](../QM/Finite/Topology/Chern/Plaquette.lean) is uniformly $o(h^2)$ per plaquette. | [Every sufficiently fine square grid](../QM/Finite/Topology/Chern/Grid.lean) gives exactly the integer curvature integral for arbitrary frame choices. |
| G5 ✅ · [Electron–phonon vertex](proposals/superconductivity-2026-12.md) | [Linear suppression](../QM/Green/Superconductivity/Migdal.lean) of the first relative correction for transverse bands at fixed $\beta\Omega$ and coupling. | A [same-band forward process](../QM/Green/Superconductivity/ForwardVertex.lean) retains a finite correction at labels $0,-1$. |


## After the DFT expansion

Use the results above to choose which physical question to pursue next.

- **Quantum chemistry.** Combine ensemble excitation energies with [molecular perturbation theory](proposals/molecules-2026-12.md). How do forces on excited surfaces behave as two levels approach a crossing?
- **Many-body theory.** Compare what the density and the [thermal Green's function](../QM/Green/ThermalStability.lean) reveal about the same Hamiltonian. Can spectral information resolve a potential direction invisible to the ground-state density?
- **Condensed matter.** Study the dependence of thermal response on lattice size. Can [nearsightedness](../QM/Finite/Bands/Nearsightedness.lean) control the effect of a distant perturbation on local densities uniformly in volume?

## Working conventions

Miguel approves definitions and theorem statements in the blueprint before proof work begins. Keep one research-scale problem active alongside shorter benchmarks. Move completed work to the [formalization log](formalization-log.md) and retain shared proposals while they cover open items. Review upstream candidates and dependencies when Physlib releases change.

[Contribution rules](AGENTS.md) · [Work locks](LOCKS.md) · [Build notes](../README.md#building)
