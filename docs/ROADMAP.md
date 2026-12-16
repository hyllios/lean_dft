# What is left to understand?

**17 December 2026** · [Lattice problems](#next) · [Molecules](#ks-dissociation) · [Larger systems](#open-problems) · [Parked questions](#parked) · [Book](#lattice-book)

🔜 In progress · ⬜ Next calculations · 🟡 Part of the argument is missing · 💡 Possible extensions · ⏸️ Set aside

**Next on the lattice** is a question about memory. After a short pulse, how does the earlier motion of the electrons affect their charge now? **The longer project** is to find the height of the [barrier between two separating hydrogen atoms](#ks-dissociation).

These questions are open in this project. The [research log](formalization-log.md) records completed calculations. The [chapter plan](proposals/lattice-book-2026-12.md) collects material for the book.

<a id="next"></a>
<a id="2-priorities"></a>

## What to tackle next on the lattice

<a id="ensemble-dft"></a>
<a id="double-excitations"></a>

### 🔜 Where does the memory of a double excitation come from?

In a symmetric Hubbard dimer an excited state can have a perfectly definite energy and **no line at all** in the linear charge spectrum. Putting a small weight on that state in an ensemble still reveals its energy. Breaking the symmetry makes the line reappear.

The [pulse calculation and matrix pole test](formalization-log.md#memory-pulse) now explain why the charge can start moving again after both charge response and current vanish. For several analytic channels, cancellation requires matching both the nullspace and the derivative on that space.

**Next calculation.** Test the matrix criterion at a frequency that coincides with a spectral line. On three sites, compare two initial Kohn–Sham states at the same density and track the changes in both independent charge differences.

[Ensemble energies (LB11)](proposals/lattice-book-2026-12.md#lb11) · [Dark states and memory (LB24)](proposals/lattice-book-2026-12.md#lb24)

### ⬜ Can a voltage drive any prescribed motion of charge?

Draw a line cutting a lattice into two pieces. Charge can leave one piece only through the bonds that cross the line. Each bond has a maximum current set by the hopping and the occupations at its ends.

- **Start with a chain.** Suppose a proposed movie of the density respects every such speed limit. Can we find site voltages that produce it from the specified initial state? Try a graph without loops first. Look for an obstruction from the initial phases or from reaching the speed limit.
- **Return to the square.** Two initial states can have the same charges and currents yet require very different corrections in geometric TDDFT. As we approach the exceptional state, which requested motions need an unbounded correction? When can we avoid it by changing the initial state?
- **Close a loop.** A circulating current can leave all the site charges unchanged. On a graph with several loops, how many current measurements do we need in addition to the density history?

[Ordinary and geometric TDDFT, charge pumping (LB22, LB23, LB25)](proposals/lattice-book-2026-12.md#dynamics)

### 🟡 When does mixing ground states buy us a new density?

On the triangle a mixture beats every real wavefunction over part of the density line in [Chapter 8](../book/chapters/eight.tex). One complex wavefunction can match the mixture at every point. What does it cost to insist on a single state when phases alone cannot do the job?

**Next calculation.** Use the four-site model with complex hopping or the cuboctahedron from Chapter 7. Follow a line of densities through a point that requires a mixture even for complex states. Calculate the energy penalty and see how it changes when we vary one hopping. [Representability and constrained search (LB05–07)](proposals/lattice-book-2026-12.md#lb06)

### 🟡 Which superconducting fields have to connect different sites?

Two sites already teach us to ask **what is being fitted**. If we prescribe only the local charge and onsite pair amplitude, an auxiliary state may use an unmeasured pair amplitude between sites. If we prescribe the full pair matrix, that freedom disappears. Even with local data, fixing the hopping can force a degenerate reference.

**Next calculation.** Allow several independent ways of forming a pair. Determine which failures of a simple Kohn–Sham ground state can be cured by changing onsite fields and which require a field between sites. Track what the thermal reference selects on cooling. [Superconductivity (LB18)](proposals/lattice-book-2026-12.md#lb18)

**A related question about order.** A large occupation of one pair mode can coexist with zero average pair amplitude. Under what locality assumptions does an arbitrarily weak source select a nonzero amplitude in a macroscopic sample? The [collective example](formalization-log.md#collective) shows why the occupation alone cannot settle this. [Broken symmetry (LB17)](proposals/lattice-book-2026-12.md#lb17)

<a id="ks-dissociation"></a>

## Molecules and the continuum

### 🟡 Is the barrier in stretched hydrogen really there?

Put two hydrogen atoms far apart. Adding the two isolated atomic densities predicts a Kohn–Sham barrier halfway between them. The density there is exponentially small. A wavefunction can get the total energy right while getting the density in the middle completely wrong.

**The missing result** is the height of the barrier from the exact interacting ground-state density of H₂. Does the atomic prediction survive, or is there a finite correction? This is the long-term problem I would keep alongside the shorter lattice calculations.

<details>
<summary>The quantity to estimate (DS5)</summary>

Let $r$ be the exact density divided by the sum of the two atomic densities. At the symmetry point the correction to the inverted potential is $\Delta r/(4r)$ at the same orbital energy. Prove it tends to zero as the separation grows, or compute what remains. Away from the midpoint and for unequal fragments the gradient of $r$ matters too.

[Midpoint calculation and counterexample](formalization-log.md#ks-dissociation) · [Molecular ground energy](../QM/Dispersion/MolecularLowerBound.lean) · [Helbig, Tokatly and Rubio](https://arxiv.org/abs/0908.0710)

</details>

### 🟡 What can the exact density tell us at a nucleus and far away?

- **Can the density vanish at a nucleus?** For each nucleus, find at least one arrangement of the other electrons for which the fermionic ground-state wavefunction remains nonzero when an electron sits on that nucleus. [Wilson’s test (F4)](../DFT/Continuum/Coulomb/NuclearDensity.lean)
- **Can we recover the molecular potential directly?** For two electrons, inversion differentiates $\sqrt{\rho/2}$ twice. Derive the estimates needed to recover the nuclear singularity and the far tail from the interacting state itself. [Near a nucleus](../DFT/Continuum/General/Inversion/Cancellation.lean) · [Far away (E9)](../DFT/Continuum/General/Inversion/Asymptotic.lean)

<a id="open-problems"></a>
<a id="track-m"></a>
<a id="track-f"></a>
<a id="track-e"></a>
<a id="track-g"></a>
<a id="track-b"></a>

## Larger systems and more particles

### 🟡 How local is the local-density approximation?

Place two boxes side by side, one with twice the mean electron density of the other. How much energy can the electrons save by correlating their motion across the dividing wall? If the saving survives at the scale of the bulk correlation energy, treating each box independently misses a leading contribution.

<details>
<summary>The two-box test and the longer-term goal (F6)</summary>

Start with mean particle counts $N$ and $2N$. Write $F_N(f)=E(Nf\,dx)/N^{4/3}$ for the scaled classical indirect energy. On a fixed grid of equal cubes take profiles $f_i$ constant on their respective cubes, of positive integer mass and extended by zero. The target is

$$
\sum_i F_N(f_i)-F_N\left(\sum_i f_i\right)\longrightarrow 0.
$$

Then bound the error from a finite reference cube and include the quantum kinetic energy.

[Correlation between cubes](../QM/ManyBody/UniformGas/Correlation.lean) · [Finite cube error](../QM/ManyBody/UniformGas/TotalError.lean) · [Quantum case](https://arxiv.org/abs/1903.04046)

</details>

### 🟡 Two more questions with partial answers

- **Can we trust the potential recovered on a finer grid?** Keep the circumference of a ring fixed. Extend the limit to particles interacting only at contact. Find weaker conditions under which the fitted potentials converge, especially when several potentials give the same density. Growing the ring is a separate problem. [Interactions](formalization-log.md#singular-ring) · [Inverse potentials (F2)](formalization-log.md#mesh-inverse)
- **Which occupation numbers can come from one fermionic wavefunction?** The usual Pauli bounds leave extra restrictions for pure states. Extend the criterion to at least three particles in eight or more orbitals, with at least twice as many orbitals as particles. [Generalized Pauli constraints (B7)](proposals/pauli-constraints-2026-12.md)

<details>
<summary>Precise targets for the ring and the occupation numbers</summary>

- **F2.** Relax the dual norm bounds and uniqueness assumptions on the inverse. Keep the continuum limit at fixed length separate from the thermodynamic limit.
- **B7.** For $N\ge3$, $2N\le d$ and $d\ge8$, derive flag incidence from nonzero Schubert coefficients for necessity and construct vertex polynomials for sufficiency.

</details>

<a id="parked"></a>

## ⏸️ Set aside

### How cold must a nearly isotropic magnet be to order?

**G7i is parked.** The [current XXZ bound](../QM/ManyBody/Lattice/Order/Grouped/Threshold.lean) for a quarter spin per site has an extra factor $1/\Delta$. The unresolved target is $\beta_{1/4}(\Delta)=O(\log(1/\Delta))$ as the anisotropy $\Delta$ goes to zero. Leave this out of the proof queue.

<a id="bose-dft"></a>
<a id="four-agreed-bose-questions-in-order"></a>

### Bose gases

Griffin’s theory prescribes both the total density and the condensate amplitude. The difference between the density and the squared amplitude is the depletion. The interesting comparison with superconductivity is how the answer changes when we allow the auxiliary system to create pairs.

1. **A ring in a magnetic field.** Above the four-site degeneracy threshold, which data can one pure state reproduce? Allow different depletion on each site, including zero on some sites. [Magnetic hopping (G18)](proposals/superconductivity-2026-12.md#bose-ground)
2. **A gas with local repulsion.** At intermediate temperature, can the ideal reference still need an external source when the physical source goes to zero in a growing sample? [Source removal (G19)](proposals/superconductivity-2026-12.md#bose-local)
3. **Two and three dimensions.** At positive temperature, can every positive depletion profile be fitted? If so, is the potential unique? [Continuum inverse (G20)](proposals/superconductivity-2026-12.md#bose-continuum)

<a id="drafts-awaiting-review"></a>
<a id="track-n"></a>
<a id="track-h"></a>
<a id="track-k"></a>
<a id="track-l"></a>

## 💡 Possible extensions

- **Molecular forces.** What happens to forces inferred from ensemble energies when two excited surfaces nearly cross? [Molecular perturbation theory](proposals/molecules-2026-12.md)
- **Spectroscopy.** When can adding or removing an electron reveal a potential hidden from the ground-state density? Extend the [square example](formalization-log.md#propagator) to [thermal Green’s functions](../QM/Green/ThermalStability.lean).
- **Locality.** How far away must a perturbation be before its effect on the density becomes negligible, independently of sample size? Extend the [band estimates](../QM/Finite/Bands/Nearsightedness.lean) beyond the [boundary examples](formalization-log.md#boundary).

<a id="lattice-book"></a>

## 📖 The book

All 33 chapters of *The Mathematics of Density Functional Theory and Related Approaches on a Lattice* have first drafts. [Read the book](../book/lattice-dft.pdf) · [Find a chapter or figure](../book/README.md) · [Review the outline and open questions](proposals/lattice-book-2026-12.md#outstanding)

The last two chapters add sites in different ways. [Chapter 32](proposals/lattice-book-2026-12.md#lb31) grows a sample and follows its boundary and bulk response. [Chapter 33](proposals/lattice-book-2026-12.md#lb32) refines a mesh and ends with the [open question about the barrier in hydrogen](#ks-dissociation).

Three routes through the book connect the foundations to later chapters.

1. **Two sites, one electron.** Plot the charge imbalance against bias. Turn the graph around to read off the potential. Then turn down the hopping and watch the inverse become ambiguous. [Foundations](proposals/lattice-book-2026-12.md#foundations) · [Ground states and KS theory](proposals/lattice-book-2026-12.md#ground)
2. **An excitation we cannot see.** Follow one state from an ensemble energy through a disappearing spectral line to a nonlinear experiment that reveals it. [Ensemble DFT](proposals/lattice-book-2026-12.md#lb11) · [Dynamics and transport](proposals/lattice-book-2026-12.md#dynamics)
3. **When is a Cooper pair a boson?** Work out the exact two-state correspondence on one site. Let an electron hop and break the pair. Compare what a superconducting reference, a hard-core boson and Griffin’s ordinary boson can reproduce as they cool. [Broken symmetry](proposals/lattice-book-2026-12.md#broken)

The other parts ask [what we learn by measuring more than charge](proposals/lattice-book-2026-12.md#variables) and [what survives in related theories and larger systems](proposals/lattice-book-2026-12.md#related). The [proof guide](proposals/lattice-book-2026-12.md#guide) connects these stories to the blueprint.

---

<details>
<summary>Project conventions</summary>

Miguel reviews definitions and theorem statements in the blueprint before proof work begins. The overnight roadmap work was pre-approved on 15 December 2026. Keep one longer research problem alongside shorter calculations. Move completed work to the research log. Keep shared proposals while they cover open questions. Review upstream candidates and dependencies when Physlib releases change.

</details>

[Main results](MAIN_RESULTS.md) · [Research log](formalization-log.md) · [Contribution rules](AGENTS.md) · [Work locks](LOCKS.md) · [Build notes](../README.md#building)
