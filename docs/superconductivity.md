# Superconductivity in two sites

**Can a zero-temperature Kohn–Sham superconductor reproduce both the charge and the pairing of an interacting system?** If the reference state must be a single Bogoliubov vacuum, the answer can be **no**. Two sites already suffice. The example below is proved in Lean.

## Start with one orbital

Think of the simplest BCS state,

$$
|\psi\rangle=u|0\rangle+v|\uparrow\downarrow\rangle,\qquad |u|^2+|v|^2=1.
$$

The mean electron number is $n=2|v|^2$. The pair amplitude $k=\langle c_\downarrow c_\uparrow\rangle=u^*v$ measures the coherence between the empty and doubly occupied states. Writing $p=n/2$ gives

$$
|k|^2=p(1-p).
$$

Once you know the charge, you know the magnitude of the pair amplitude. The phase is still free.

## Now let two orbitals interact

Put a spinful orbital on each of two sites, A and B. Switch off hopping. Let electrons on different sites repel each other, and apply a field on each site that creates or removes a pair. The fields give us finite pairing amplitudes in a small system. This example makes no claim of spontaneous symmetry breaking.

For the [Hamiltonian and coefficients used here](proposals/superconductivity-2026-12.md#scdft), the unique ground state has energy $-5$ and is

$$
|\Psi\rangle=\frac{|0\rangle+2|A\rangle+3|B\rangle+4|AB\rangle}{\sqrt{30}}.
$$

Here $|A\rangle$ means a pair on A only, and $|AB\rangle$ means a pair on each site. The [ground-state proof](../DFT/Lattice/Bridge/PairedSites.lean) checks the full 16-dimensional Fock space, including configurations with unpaired electrons.

**Why does the coefficient 4 matter?** If the sites were independent, the first three amplitudes would force the fourth to be $2\times3=6$. Instead it is 4. The state of A depends on whether B is occupied. Looking at just A, we lose some of the coherence between empty and doubly occupied.

| Site | Mean charge $n$ | Pair amplitude $k$ | $p(1-p)-\lvert k\rvert^2$ |
|---|---|---|---|
| A | $4/3$ | $7/15$ | $1/225$ |
| B | $5/3$ | $11/30$ | $1/225$ |

The arithmetic is simple. A is occupied in the terms with amplitudes 2 and 4, so $n_A=2(2^2+4^2)/30$. Removing a pair from A connects the second term to the first and the fourth to the third, so $k_A=(1\cdot2+3\cdot4)/30$. The common deficit is $(1\cdot4-2\cdot3)^2/30^2$. Every pair amplitude between different sites vanishes.

## Could a more clever reference system work?

A general Bogoliubov vacuum can entangle sites too. The single-orbital argument alone would miss this possibility. And superconducting DFT only asks us to reproduce the site charges and the full pair matrix. The reference system can choose its own normal correlations between sites.

Here is what closes that loophole. For a [Bogoliubov vacuum](../QM/ManyBody/BogoliubovVacuum.lean), the generalized density matrix is a projector. Its normal and anomalous blocks $\gamma$ and $\kappa$ obey

$$
\gamma-\gamma^2=\kappa^\dagger\kappa,\qquad
\kappa\gamma=\gamma^{\mathsf T}\kappa .
$$

The first equation makes $\gamma$ commute with $\kappa^\dagger\kappa$. In this example the latter distinguishes the sites because the two pair amplitudes have **different magnitudes**. Hence $\gamma$ cannot mix A and B. The second equation makes the two spin occupations equal on each site and eliminates spin coherences there. The single-orbital equation is now unavoidable.

Both sites miss it by exactly $1/225$. The [two-site criterion](../DFT/Lattice/Bridge/PairingCompletion.lean) and [interacting example](../DFT/Lattice/Bridge/PairedSiteDensities.lean) rule out **every** choice of the missing normal matrix entries.

The [converse](../QM/ManyBody/Pairing/ProjectorInverse.lean) also holds when we can choose the hopping. For a compatible projector, assign one unit of energy to occupying each mode that should be empty. Each empty-mode constraint halves the number of possible states. Starting from 16, four constraints leave exactly one.

## How soon does the projector condition fail?

Turn the repulsion up from zero by multiplying it by $\lambda$. At $\lambda=1$ we recover the example above. Why would first-order perturbation theory miss the effect?

The [first-order argument](../QM/ManyBody/PairingResponse.lean) works in any finite dimension. Every eigenvalue of the generalized density $\Gamma$ lies between zero and one. For any vector $x$, the number

$$
f_x(\lambda)=\langle x|(\Gamma-\Gamma^2)|x\rangle
$$

is therefore nonnegative. At a projector it is zero. If $\Gamma$ is differentiable and physical on **both** sides of zero, each $f_x$ has a minimum there. Its slope vanishes. This gives $P\Gamma'+\Gamma'P=\Gamma'$ with $P=\Gamma(0)$. First order alone cannot tell us whether the projector survives.

The [two-site calculation](../DFT/Lattice/Bridge/PairingPerturbation.lean) tells us what happens next. Write the four real normalized amplitudes as $(a,b,c,d)$ in the order used above. Both sites have the same deficit $\delta=(ad-bc)^2$. The four Schrödinger equations give

$$
(2E+35/6)(ad-bc)=\tfrac{25}{12}\lambda ad.
$$

So the amplitude difference starts linearly and **the deficit starts quadratically**. On a continuous eigenbranch with $a(0)d(0)\ne0$ and $2E(0)+35/6\ne0$, its coefficient is

$$
\lim_{\lambda\to0}\frac{\delta(\lambda)}{\lambda^2}
=\left[\frac{25a(0)d(0)}{12(2E(0)+35/6)}\right]^2>0.
$$

This mirrors the first- and second-order distinction in [Schmidt, Benavides-Riveros and Marques (2019)](https://doi.org/10.1103/PhysRevB.99.024502). Lean assumes the continuous branch for this four-state calculation. The paper's homogeneous electron gas calculation lies outside this proof.

## Can an ensemble rescue the densities?

**Yes, but at zero hopping the price is complete degeneracy.** Here is the key observation. A state with some weight in every direction of the 16-dimensional Fock space has exactly the same measured charges and pair amplitudes as our pure ground state. One such state is

$$
\sigma=\frac{I+|z\rangle\langle z|}{7560},\qquad
|z\rangle=24|0\rangle+26|A\rangle+44|B\rangle+66|AB\rangle .
$$

At zero hopping, the reference energy depends only on the measured charges and pair amplitudes. If any matching ensemble has the lowest energy, so does $\sigma$. Even one excited level would raise its mean energy, because $\sigma$ gives that level positive weight. **All 16 levels must therefore have the same energy.**

The [ensemble theorem](../DFT/Lattice/Bridge/PairingEnsemble.lean) also lets us prescribe any hopping in the reference system while keeping the target data in the table fixed. Some choice of site potentials and pair fields then gives a matching ground-state ensemble. That ensemble may differ from $\sigma$.

## What if electrons can hop?

[Turn on the same small hopping](../DFT/Lattice/Bridge/PairingStability.lean) in both systems. The interacting ground state stays unique, but its charges and pair amplitudes change. Even the new data cannot come from a Bogoliubov vacuum. The reason is geometric. All the data allowed by a projector form a compact set. Our example starts outside it, at a positive distance, and the interacting ground state moves continuously.

The ensemble construction survives too. Add the change of the interacting ground-state projector to $\sigma$. For small enough hopping the result still has positive weight in every direction and gives precisely the new data.

**Could a unique quadratic ground state still work?** No. Lean now proves that [every such state is a Bogoliubov vacuum](../QM/ManyBody/QuadraticFermions.lean), even allowing arbitrary normal hopping and pair fields. A ground-state ensemble on a one-dimensional ground space would have to be that same pure state. [Degeneracy is therefore necessary](../DFT/Lattice/Bridge/PairingDegeneracy.lean). At small nonzero hopping this argument does not count how many levels coincide.

## Does warming the reference help?

**Any positive temperature works.** Even with the hopping fixed, we can adjust just the two site potentials and the pair fields. The [finite-dimensional Gibbs theorem](../DFT/Scope/Thermal.lean) says exactly when this works. Some full-rank state has to give the target measurements. We have just constructed one. Matching these measurements leaves other correlations free.

**What if we want the entire one-electron matrix too?** Allow the hopping to change. Diagonalize the generalized density and assign each occupation $p$ an energy $k_BT\log[(1-p)/p]$. The [inverse theorem](../QM/ManyBody/Pairing/StrictBounds.lean) says this works for every full-rank interacting state. Occupations exactly zero or one would require infinite energies at positive temperature.

At zero hopping we can [keep the same mixed state](../DFT/Lattice/Bridge/PairingThermal.lean) all the way down by scaling every field in proportion to temperature. The Gibbs weights depend only on energy differences divided by temperature. The splittings shrink at precisely the rate needed to preserve the populations.

**Freezing the fields gives a different answer.** If the measurements approached our target, the limiting energy would force complete degeneracy. A scalar Hamiltonian gives the maximally mixed state at every temperature, with no pairing at all. The nonzero pair amplitudes rule that out.

**With hopping fixed and nonzero**, the low and high excitations behave differently. The [first level spacing](../DFT/Lattice/Bridge/PairingGap.lean) must vanish at least as fast as temperature. Otherwise the Gibbs state would put too much weight on a single vacuum. More precisely, every exact fit needs a fraction $\delta>0$ of its weight outside any one such vacuum. The energy cost of that fraction is at least $\delta$ times the gap, while thermal mixing can pay at most $k_BT\log 16$.

There is still a [finite spread of energies](../DFT/Lattice/Bridge/PairingWidth.lean). Put one electron in a symmetric or antisymmetric combination of the two sites. The site charges are the same and all pair amplitudes vanish in both states. Their energies differ by $2|t|$ from hopping alone. So at least one of the 15 spacings is at least $2|t|/15$. The index of that spacing may depend on the temperature.

We can also say [which levels lose their weight](../DFT/Lattice/Bridge/PairingSpectrum.lean). Quadratic fermion spectra have mirror symmetry on the full Fock space. The top spacing equals the bottom one, and the upper eight levels all lie at least $|t|$ above the bottom. For nonzero hopping these eight empty out on cooling.

To see the link, label the levels from the bottom and call their limiting probabilities $p_i$. If $p_i>0$ then $(E_i-E_0)/(k_BT)$ tends to $\log(p_0/p_i)$. A level whose probability vanishes moves infinitely far away in units of $k_BT$. Its absolute energy difference can still shrink.

**Which mixture do we get at zero temperature?** Among all states that reproduce the measurements, first minimize the energy of the fixed part of the Hamiltonian. If there is a tie, take the mixture with the largest entropy. [This rule](../DFT/Scope/ThermalSelection.lean) gives a unique limit for every exact fit to interior data.

For [our dimer](../DFT/Lattice/Bridge/PairingSelection.lean) the only fixed term is hopping. Doubling a positive hopping doubles its energy contribution and leaves the winning mixture unchanged. Changing the sign exchanges the minimum and maximum. At zero hopping every matching state ties in energy, so entropy alone decides. This gives three different limiting states. Only the zero-hopping one has full rank.

### Exactly four states keep weight

For any fixed $t\ne 0$, the reference gains as much hopping energy as the measured charges and pairing allow. The [optimal coherence](../DFT/Lattice/Bridge/Cooling/Optimum.lean) between A and B is the same for both spins. Its sign follows $t$, and its magnitude solves

$$
 |q|^2+\frac{\sqrt{26}}{10}|q|=\frac1{225}.
$$

That $1/225$ is precisely the deficit we found on each site. The best allowed coherence is tiny, $|q|\simeq0.00857$. At this point two independent quasiparticle modes are empty. Two others still have a small occupation $a\simeq0.00882$ each. They give [four configurations](../DFT/Lattice/Bridge/Cooling/Spectrum.lean).

| Occupied among the two remaining modes | Limiting probability | Excitation energy divided by $k_BT$ |
|---|---|---|
| Neither | $(1-a)^2$ | $0$ |
| First only | $a(1-a)$ | $L$ |
| Second only | $a(1-a)$ | $L$ |
| Both | $a^2$ | $2L$ |

Here $a=(1-\sqrt{1-4\sqrt{26}|q|/5})/2$ and $L=\log[(1-a)/a]\simeq4.722$. The most likely configuration gets about 98.24% of the weight. That last 1.76% survives even as $T$ goes to zero. The other twelve levels lose all their weight.

### What happens to the other twelve levels?

There is just one finite energy scale left, $\omega=12|t|/\sqrt{10}\simeq3.795|t|$. Each of the two empty quasiparticle modes costs $\omega$ to occupy. This gives the [whole spectrum](../DFT/Lattice/Bridge/Cooling/Absolute.lean) measured from the lowest level. Four states approach zero, eight approach $\omega$ and four approach $2\omega$.

**A vanishing pair amplitude can require a finite pair field.** We imposed zero pairing between A and B. Hopping couples two sites that each have a condensate amplitude. To keep the intersite amplitude zero the reference needs a compensating singlet field between the sites. In our [Bogoliubov generator convention](../DFT/Lattice/Bridge/Cooling/Sources.lean) its coefficient tends to $t\sqrt{26/10}$. Both onsite pair fields and both scalar potentials stay finite and nonzero too. These statements concern the effective fields in the quadratic Hamiltonian. Several choices of redundant source coordinates describe the same operator.

## Can a finite system keep pairing when we switch off the source?

At fixed positive temperature, take any [finite fermion system](../QM/ManyBody/Pairing/Source.lean) whose Hamiltonian conserves particle number. Interactions are allowed. Add a pair source $V$ consisting of pairs of annihilators and their adjoints. As long as $V$ is a nonzero operator, the Gibbs state has $\langle V\rangle<0$, so at least one pair amplitude is nonzero. The full matrix of amplitudes even determines the source operator at fixed background and temperature.

On switching off the source, every amplitude goes continuously to zero. This argument takes the source to zero while the system is finite. It leaves room for spontaneous order when the volume goes to infinity first.

## When is the first electron–phonon vertex correction small?

Take two half-filled bands. One disperses along $x$, the other along $y$. A local Einstein phonon switches the electron between them. The internal momentum average then splits into two independent averages. Each stays bounded even at very low frequency. Holding $\beta\Omega$ and $\lambda=2g^2/(\Omega E)$ fixed, the [first correction relative to the bare vertex](../QM/Green/Superconductivity/Migdal.lean) shrinks at least linearly with $\Omega/E$ for every external momentum and Matsubara label. At zero frequency transfer the linear coefficient is nonzero for positive coupling.

Now let the phonon scatter the electron **within one band at zero momentum transfer**. Both propagators sample the same energy. For external frequencies $\pi T$ and $-\pi T$, one term in the sum straddles the Fermi surface in frequency. The small prefactor cancels against the frequency denominator. The [relative correction](../QM/Green/Superconductivity/ForwardVertex.lean) approaches $-\lambda/2$ in our sign convention. Both calculations use a flat density of states and free propagators.

## Other superconductivity results in the library

- **Can pairs order when the anomalous expectation vanishes?** Yes. In a [fixed-number η-pair state](../QM/ManyBody/EtaPairing.lean) a single pair mode has occupation proportional to system size at fixed filling strictly between zero and one, even though $\langle cc\rangle=0$.
- **Can repulsion generate attraction?** The [Kohn–Luttinger calculation](../DFT/Continuum/HEG/KohnLuttinger.lean) gives an attractive second-order p-wave contribution for a three-dimensional spherical Fermi sea with repulsive contact coupling.
- **When does the linearized gap equation admit a nonzero solution?** In the [finite-frequency Eliashberg model](../QM/Green/Superconductivity/Eliashberg.lean), precisely when the pairing matrix has eigenvalue one. This leaves the nonlinear transition and removal of the frequency cutoff open.
- **How does the particle–hole description connect to Fock space?** For [one paired orbital](../QM/Green/TwoMode/Nambu.lean), the full retarded Green matrix agrees with the Bogoliubov–de Gennes resolvent, including its anomalous entries.
