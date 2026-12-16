# Superconductivity, electron–phonon theory and Bose condensates (G1–G20)

**G1–G17 have proofs for the models and hypotheses below.** G18 gives the [ground-state range](#bose-ground) with a linear source alone and with general pairing. For real hopping the uniform onsite inverse is proved in the positive-depletion interior. A four-site magnetic example has a sharp threshold at fixed onsite pairing. Nonuniform depletion with flux, boundary profiles and degeneracy remain partly open. G19 covers the ideal cubic gas and a model with repulsion in momentum space. Local repulsion is the last of the [four agreed Bose priorities](../ROADMAP.md#four-agreed-bose-questions-in-order). [G20](#bose-continuum) characterizes the thermal inverse and grid convergence on the ring. In two and three dimensions it gives a local inverse for both Griffin variables near any positive constant depletion. The [roadmap](../ROADMAP.md) records the scope of statement pre-approval. See the [physics summary](../superconductivity.md).

## Overview

For G1, antisymmetry of the equal-time pairing matrix and its vanishing in number-conserving states are proved. The exact retarded Green matrix for a paired spinful orbital is also proved, including its normal and anomalous entries. The generalized one-body density matrix is a positive contraction for every finite-mode density matrix, including states with nonzero pairing. G2 gives the exact occupation and its fixed-filling limit for the number-conserving η-pair state. G5 treats the first vertex correction in two specified geometries. G7 uses a real-space rotation estimate uniform in volume. [Pairing matrix](../../QM/ManyBody/Pairing.lean) · [Nambu resolvent](../../QM/Green/TwoMode/Nambu.lean)

| ID | Topic | First Lean milestone |
|---|---|---|
| G1 ✅ | Nambu–Gor’kov space | Proved the generalized density bounds and identified the normal and anomalous entries of the paired-orbital Green matrix. |
| G2 ✅ | Off-diagonal long-range order (ODLRO) | Proved the staggered pair occupation and its scaling at fixed filling. |
| G3 ✅ | Minimal coupling | Proved gauge covariance for lattice Peierls hopping, closed-walk flux invariance, and gauge invariance of the H¹ magnetic kinetic form on the unit ring. |
| G4 ✅ | Adiabatic approximation | Prescribed-path leakage and the coupled finite-lattice Born–Oppenheimer approximation on the nuclear time scale. |
| G5 ✅ | One-loop Migdal estimate | Linear suppression for transverse bands and a nonvanishing intraband forward limit. |
| G6 ✅ | Eliashberg equations | The finite-grid normal solution, mass and gap derivatives, and eigenvalue-one pairing criterion are proved. |
| G7 ✅ | Mermin–Wagner theorem | The thermal Bogoliubov inequality and a harmonic rotation profile give absence of spontaneous magnetization in one and two dimensions. |
| G8 ✅ | Kohn–Luttinger mechanism | Exhibit an attractive angular-momentum component of the second-order Cooper vertex in a specified weakly repulsive model. |
| G9 ✅ | [Zero-temperature SCDFT](#scdft) | Proved the vacuum theorem for simple quadratic ground states and the two-site projector completion test. |
| G10 ✅ | [Interacting two-site example](#scdft) | Excluded all projector completions at zero and sufficiently small hopping. |
| G11 ✅ | [Degeneracy and cooling](#scdft) | Proved ensemble existence at small hopping, complete degeneracy at zero hopping and the fixed-field cooling obstruction. |
| G12 ✅ | [Perturbing a projector](#scdft) | Proved first-order idempotence in finite dimension and the quadratic coefficient on a continuous paired eigenbranch. |
| G13 ✅ | [Thermal SCDFT](#thermal) | Characterized the Gibbs range for arbitrary Hermitian observables at fixed hopping in finite dimension. |
| G14 ✅ | [Griffin’s Bose functional](#bose) | Proved the inverse for the untruncated number ladder in displaced coordinates. |
| G15 ✅ | [Cooling at fixed data](#cooling) | Solved the limiting effective fields and all excitation gaps of the G10 dimer. |
| G16 ✅ | [Spontaneous order](#spontaneous) | Order of limits for ideal modes and for a repulsive mode with a growing cutoff. |
| G17 ✅ | [Thermal Bose inverse](#bose-thermal) | Strictly positive site depletion is necessary and sufficient for a unique fit in displaced normal coordinates. |
| G18 🟡 | [Bose ground states](#bose-ground) | Fixed uniform pairing fits the strictly positive interior at real hopping. Magnetic hopping can force degeneracy there. General pairing fits all nonnegative depletions. |
| G19 ✅ | [Bulk Bose inverse](#bose-volume) | For a repulsive momentum model at fixed density, the ideal auxiliary source can survive physical source removal when volume goes first. |
| G20 🟡 | [Continuum Bose DFT](#bose-continuum) | The ring inverse and mesh convergence are proved. In two and three dimensions the thermal inverse holds locally. Global representability and zero-temperature pairing remain open. |


## Milestones


**Pairing and electromagnetic fields**

- **G1 ✅ Nambu–Gor’kov and Bogoliubov–de Gennes (BdG).** With field order `(c, c†)`, the generalized one-body density matrix satisfies `0 ≤ Γ ≤ I`. Its lower-left block is the antisymmetric pairing matrix, which vanishes when the state commutes with total number. For one spinful orbital with a complex pairing source, the retarded Fock-space Green matrix equals the BdG resolvent and reduces to the diagonal particle and hole propagators at zero source. [Generalized one-body density matrix](../../QM/ManyBody/Pairing.lean) · [Paired-orbital Green matrix](../../QM/Green/TwoMode/Nambu.lean) · [Nambu](https://doi.org/10.1103/PhysRev.117.648)
- **G2 ✅ Yang’s pair ODLRO.** In the normalized state of `m` on-site pairs on `L > 0` sites, the site amplitudes `(-1)^i/√L` form an eigenvector of the on-site two-particle density matrix with occupation `m(L−m+1)/L`. Each up–down pair appears once in the on-site matrix. The full ordered-pair 2-RDM has the normalized antisymmetric staggered mode as an exact eigenvector with twice this occupation. The on-site occupation per site converges to `ν(1−ν)` at filling `m/L → ν`, and the anomalous expectation vanishes at every size. [Lean proof](../../QM/ManyBody/EtaPairing.lean) · [Yang’s criterion](https://doi.org/10.1103/RevModPhys.34.694) · [η-pairing construction](https://doi.org/10.1103/PhysRevLett.63.2144)
- **G3 ✅ Minimal coupling.** On a finite lattice, a hop from site j to i acquires the phase exp(iAᵢⱼ), with charge divided by ℏ included in the angle. A site phase difference gives unitary conjugation of the Hamiltonian and preserves the spectrum. On a closed walk the link phases determine the flux modulo 2π. On the unit ring with charge absorbed into A, a periodic real C¹ phase maps H¹ states into H¹ and preserves the quadratic form for `−i∂ − A` when A is shifted by χ′. [Lattice theorem](../../QM/Finite/Peierls.lean) · [Ring kinetic form](../../QM/ManyBody/Torus/Ring/MagneticForm.lean)
- **G4 ✅ Electronic and nuclear time scales.** Along a prescribed trajectory `R(t/T)` with a smooth, uniformly gapped electronic eigenspace, the probability of leaving the band at time `T` is bounded by `C/T²`. The same constant works for every traversal time and every normalized initial state in the eigenspace. The [coupled theorem](../../QM/Finite/BornOppenheimer.lean) treats quantum nuclear motion on a fixed finite lattice. At mass M the full Hamiltonian adds the nuclear kinetic matrix T divided by M to the site-dependent electronic Hamiltonian. For level b the effective Hamiltonian has potential E(x,b) and hopping T(x,y) times the overlap of the two electronic eigenvectors, divided by M. This retains both the Berry phase and the modulus of the overlap. Whenever the kinetic term couples (y,b) to (x,i) with i different from b, the two electronic energies must differ. Under this hypothesis the norm error for every normalized initial packet in the band is at most C/M through physical time M. The constant may depend on the lattice and the energy denominators. A continuum limit and a bound uniform under mesh refinement remain separate questions. [Physical-time probability bound](../../QM/Finite/Adiabatic.lean) · [Spohn and Teufel](https://arxiv.org/abs/math-ph/0104024)

**Electron–phonon and correlation effects**

- **G5 ✅ One-loop Migdal estimate.** At half filling use two [flat-density-of-states bands](../../QM/Green/Superconductivity/CrossedBands.lean) dispersing along perpendicular axes. A local Einstein vertex switches bands. With $\epsilon=\Omega/E$, $r=\beta\Omega>0$ and $\lambda=2g^2/(\Omega E)$ fixed as coupling parameter, the [first relative vertex](../../QM/Green/Superconductivity/Migdal.lean) is bounded by
  $|\lambda|\epsilon(\pi/2)^2\sum_{m\in\mathbb Z} r/(r^2+(2\pi m)^2)$.
  The bound covers all external Matsubara labels, mesh translations and finite frequency subsets. It survives joint removal of the momentum mesh and oscillator number cutoffs. The coefficient is attained asymptotically in magnitude at zero frequency transfer. The [normalization](../../QM/Green/Superconductivity/VertexNormalization.lean) starts from the two displacement poles of each allowed transition. For a [same-band forward vertex](../../QM/Green/Superconductivity/ForwardVertex.lean) at zero momentum transfer with labels $0,-1$, the limit is $-\lambda/2$ in our convention. These are estimates for the first diagram with free internal propagators. For the physical context see [Migdal](https://jetp.ras.ru/cgi-bin/e/index/e/7/6/p996?a=list) and the [momentum and frequency dependence of the vertex](https://arxiv.org/pdf/cond-mat/9806012).
- **G6 ✅ Finite Matsubara Eliashberg theory.** The isotropic model uses an Einstein phonon, a symmetric frequency cutoff, a real even gap and zero Coulomb pseudopotential. Integrating the normal and anomalous Nambu entries over a flat band gives the two Matsubara weights. The mass is at least one, the normal gap is zero, and the Fréchet derivative of the gap update has a nonzero fixed vector exactly when the pairing matrix has eigenvalue one. A single frequency pair gives an exact threshold at coupling one for $\beta=\pi$, $\Omega=2$. Frequency-cutoff removal, nonlinear bifurcation and control of the vertex approximation are separate research targets. [Lean proof](../../QM/Green/Superconductivity/Eliashberg.lean) · [Imaginary-axis equations](https://docs.epw-code.org/Theory.html)
- **G7 ✅ Mermin–Wagner.** For any sequence of nonempty finite subsets of the square lattice, including chains, take isotropic Heisenberg exchange with uniformly bounded weights and a common finite range in the square-lattice distance. The spin matrices obey the local rotation relations and a uniform bound on the transverse and longitudinal components. At fixed positive temperature the local longitudinal magnetization tends to zero with the field, uniformly in volume and observation site. Consequently the thermodynamic limsup of the absolute mean magnetization tends to zero as the field goes to zero. The proof uses the [thermal Bogoliubov inequality](../../QM/Finite/Bogoliubov.lean), an exact [rotation double commutator](../../QM/ManyBody/Lattice/SpinRotation.lean) and a [harmonic profile on square shells](../../QM/ManyBody/Lattice/MerminWagner.lean). It allows signed, nonuniform exchange. The geometry excludes long bonds across periodically identified edges of growing boxes. A superconducting U(1) version needs its own order parameter and interaction hypotheses; algebraic correlations in two dimensions are compatible with vanishing spontaneous order. [Finite Gibbs theory](../../QM/Finite/Gibbs.lean) · [Mermin and Wagner](https://doi.org/10.1103/PhysRevLett.17.1133) · [Hohenberg](https://doi.org/10.1103/PhysRev.158.383)
- **G8 · Kohn–Luttinger (complete).** For a three-dimensional spherical Fermi sea with repulsive opposite-spin contact coupling $g$ and single-spin density of states $ν$, the transverse occupation-difference integral gives the static Lindhard bubble. Its crossed contribution gives the exact normalized p-wave projection $-g^2ν(2\log 2-1)/5<0$. The coefficient is for the Cooper vertex through second order. A transition-temperature prediction would require additional analysis. [Lean proof](../../DFT/Continuum/HEG/KohnLuttinger.lean) · [Kohn and Luttinger](https://doi.org/10.1103/PhysRevLett.15.524)

<a id="scdft"></a>

## Superconducting DFT at zero temperature

**Updated 2026-12-15.** The zero-hopping example now separates projector representability from ensemble representability. G12 explains the order at which the deficit appears.

Can a noninteracting Bogoliubov–de Gennes (BdG) system reproduce the spin-summed site densities $n_i$ and the full anomalous matrix $\kappa_{ab}=\langle c_a c_b\rangle$ of an interacting superconductor? These are the electronic variables in our lattice version of [Oliveira, Gross and Kohn](https://doi.org/10.1103/PhysRevLett.60.2430). The motivation is the [zero-temperature representability problem of Schmidt, Benavides-Riveros and Marques](https://doi.org/10.1103/PhysRevB.99.024502). Work on the full finite Fock space with explicit pair sources. Spontaneous symmetry breaking in the thermodynamic limit is a separate question.

### G9 · Can the missing normal matrix entries restore idempotence?

The [vacuum theorem](../../QM/ManyBody/BogoliubovVacuum.lean) starts with a unitary transformation of the doubled field into annihilators and their adjoints. If the transformed annihilators kill the state, the transformed generalized density is $\operatorname{diag}(0,I)$. Hence the original [generalized one-body density matrix](../../QM/ManyBody/Pairing.lean) is also a projector. The [quadratic ground-state theorem](../../QM/ManyBody/QuadraticFermions.lean) constructs such a transformation whenever the quadratic Hamiltonian has a simple lowest eigenvalue on the full finite Fock space.

With $\gamma_{ab}=\langle c_a^\dagger c_b\rangle$, the block equations include

$$
\Gamma=\begin{pmatrix}\gamma&\kappa^\dagger\\ \kappa&I-\gamma^T\end{pmatrix},
\qquad \gamma-\gamma^2=\kappa^\dagger\kappa,
\qquad \kappa\gamma=\gamma^T\kappa .
$$

Only the traces of the onsite blocks of $\gamma$ are prescribed. Even if the interacting $\Gamma$ fails idempotence, a different $\gamma$ might work. Allow arbitrary normal intersite coherences and spin polarization.

Take two sites with $\kappa=\operatorname{diag}(k_A J,k_B J)$ and $J=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$. Suppose both amplitudes are nonzero and $|k_A|\ne |k_B|$. The first equation forces $\gamma$ to commute with $\kappa^\dagger\kappa$, whose two distinct eigenvalues separate the sites. The second equation then forces each onsite block to be scalar, $p_i I$ with $p_i=n_i/2$. This gives a test involving only the prescribed densities,

$$
p_i(1-p_i)=|k_i|^2 \qquad (i=A,B).
$$

The [two-site theorem](../../DFT/Lattice/Bridge/PairingCompletion.lean) also proves the converse for projector completion. If both equations hold, the scalar blocks give the unique completion. The [general inverse](../../QM/ManyBody/Pairing/ProjectorInverse.lean) realizes every compatible projector on finite Fock space as a simple quadratic ground state. It assigns unit excitation energy to each independent empty mode. A prescribed kinetic operator imposes an additional constraint.

<a id="fixed-hopping"></a>

#### A projector can fail the fixed-hopping test

**Candidate example, analytic argument only.** At half filling prescribe uniform real onsite singlet amplitude $1/2$ and zero intersite pairing, so $\kappa=I_{\rm sites}\otimes J/2$. This is attained by a product of equal empty and doubly occupied superpositions with a common phase. The bound $\Gamma-\Gamma^2\ge0$ forces $(\gamma-I/2)^2\le0$, hence $\gamma=I/2$. The completion is a projector.

In the reduced singlet basis $(c_\uparrow,c_\downarrow^\dagger)$ the covariance is $\tfrac12\left(\begin{smallmatrix}I&I\\I&I\end{smallmatrix}\right)$ up to a common sign on the off-diagonal blocks. Stationarity under $\left(\begin{smallmatrix}h&\Delta\\\Delta^\dagger&-h^T\end{smallmatrix}\right)$ requires the commutator to vanish. Its off-diagonal block gives $h+h^T=0$, independent of $\Delta$. Any prescribed nonzero real spin-independent hopping violates this, even for an ensemble supported on a ground eigenspace. This example lies on the boundary of the attainable set. Test staggered pair phases on bipartite graphs and ask which obstructions survive away from saturation.

### G10 · Two paired sites with no projector completion

The [ground-state proof](../../DFT/Lattice/Bridge/PairedSites.lean) and [density calculation](../../DFT/Lattice/Bridge/PairedSiteDensities.lean) establish the zero-hopping example. The [stability theorem](../../DFT/Lattice/Bridge/PairingStability.lean) extends the obstruction to sufficiently small real hopping.

Order the modes as $A\uparrow,A\downarrow,B\uparrow,B\downarrow$. Write $P_i=c_{i\downarrow}c_{i\uparrow}$ and let $\hat n_i$ count both spins. Start with zero hopping and repulsive intersite interaction,

$$
K=-\tfrac54\hat n_A-\tfrac53\hat n_B+\tfrac{25}{48}\hat n_A\hat n_B
  -\sum_{i=A,B}(P_i^\dagger+P_i).
$$

Write $|A\rangle=P_A^\dagger|0\rangle$, similarly for $B$, and $|AB\rangle=P_A^\dagger P_B^\dagger|0\rangle$. The unique ground state at energy $-5$ is

$$
|\Psi\rangle=\frac{|0\rangle+2|A\rangle+3|B\rangle+4|AB\rangle}{\sqrt{30}} .
$$

The proof covers all 16 configurations. Strict diagonal dominance excludes nonpositive eigenvalues of $K+5I$ in the sectors with a singly occupied site. On the four paired configurations, weighting the absolute-value inequalities for the eigenvector by $(1,2,3,4)$ excludes negative eigenvalues. At zero energy the empty-state amplitude determines the other three amplitudes.

| Site | $n_i$ | $k_i=\langle P_i\rangle$ | $p_i(1-p_i)-\lvert k_i\rvert^2$ |
|---|---|---|---|
| A | $4/3$ | $7/15$ | $1/225$ |
| B | $5/3$ | $11/30$ | $1/225$ |

All intersite pair amplitudes vanish. The two positive defects violate the G9 criterion, excluding even a vacuum with arbitrary normal hopping. The [small-hopping proof](../../DFT/Lattice/Bridge/PairingStability.lean) uses continuity of the simple interacting ground projector and compactness of the data obtained from Hermitian generalized projectors. This preserves the obstruction even when intersite pairing appears.

### G11 · Can degeneracy rescue representability?

**Proved for the fixed G10 data.** The [ensemble theorem](../../DFT/Lattice/Bridge/PairingEnsemble.lean) uses the full-rank density matrix

$$
\rho_*=\frac{I+|z\rangle\langle z|}{7560},\qquad
|z\rangle=24|0\rangle+26|A\rangle+44|B\rangle+66|AB\rangle.
$$

It reproduces the G10 charges and the entire complex pair matrix. For every state $\tau$, $\rho_*+\epsilon(\rho_*-\tau)$ remains a state for small enough $\epsilon>0$. Thus [ensemble_vrep_of_extend](../../DFT/Scope/Representability.lean) supplies site potentials, pair sources and a representing ground-state ensemble for **any fixed Hermitian internal operator** in the reference system, in particular any prescribed one-body hopping.

With only the source terms, matching the data also fixes the energy. Then $\rho_*$ is a ground-state ensemble whenever any matching ensemble is. Its invertibility forces $H=EI$.

**The same hopping in both systems.** Write $\rho(t)$ for the interacting ground projector. For sufficiently small $|t|$, $\rho_*+\rho(t)-\rho(0)$ stays positive definite and matches the new data. This proves ground-state ensemble and Gibbs representability with the prescribed hopping.

**Cooling at zero hopping.** The [cooling theorem](../../DFT/Lattice/Bridge/PairingThermal.lean) gives one Gibbs state matching the data at every $\beta>0$ with fields proportional to $1/\beta$. Fixed fields cannot even give the target in the limit. The energy bound would force the Hamiltonian to be scalar, making the Gibbs state maximally mixed with zero pairing.

**Why positive temperature matters.** For finite-dimensional Gibbs families the attainable expectations fill the relative interior of the convex set of all observable values. See [Weis, p. 6](https://arxiv.org/pdf/1202.3116#page=6). Here the hopping is fixed and only site fields and pair sources vary. A full-rank witness puts the target in that interior. This covers two physically different targets. Any finite-temperature interacting Gibbs state is itself full rank. For the two-site ground state, the separate witness is essential to this argument. Matching charges and pair amplitudes leaves higher correlations unconstrained.

The reference pair field may be nonzero. Spontaneous symmetry breaking requires a separate analysis of the thermodynamic limit followed by source removal.

### G12 · At what order does idempotence fail?

[First order](../../QM/ManyBody/PairingResponse.lean) follows from the Pauli bounds alone in finite dimension. Assume a two-sided differentiable path of positive contractions through a projector $P$. The defect $\Gamma-\Gamma^2$ is positive semidefinite and vanishes at zero. Its derivative must vanish, giving $P\Gamma'+\Gamma'P=\Gamma'$.

[Second order](../../DFT/Lattice/Bridge/PairingPerturbation.lean) uses the four-dimensional paired block of G10. Scale the repulsion by $\lambda$. For normalized real eigenvectors $(a,b,c,d)$ in the order vacuum, A, B, AB, the two site deficits obey

$$
\delta_A=\delta_B=(ad-bc)^2,\qquad
(2E+35/6)(ad-bc)=\tfrac{25}{12}\lambda ad.
$$

If $a,d,E$ are continuous at zero and both $a(0)d(0)$ and $2E(0)+35/6$ are nonzero, then

$$
\lim_{\lambda\to0}\frac{\delta_i(\lambda)}{\lambda^2}
=\left(\frac{25a(0)d(0)}{12(2E(0)+35/6)}\right)^2>0.
$$

This finite model illustrates the perturbative distinction in [Schmidt, Benavides-Riveros and Marques](https://doi.org/10.1103/PhysRevB.99.024502). The proof assumes the eigenbranch. The homogeneous electron gas calculation remains outside its scope.

<a id="thermal"></a>

## G13 · Which potentials can reproduce the thermal data?

The choice of normal field matters even when the target is specified exactly.

| Framework | Data to reproduce | Freedom in the normal field |
|---|---|---|
| [Baldsiefen, Cangi and Gross (2015), Sec. II C](https://arxiv.org/pdf/1208.4703#page=4) | Full normal one-body matrix $\gamma$ | A generally nonlocal potential reproduces the thermal occupations and orbitals. |
| [Schmidt, Benavides-Riveros and Marques (2019), Eqs. 54–55](https://arxiv.org/pdf/1903.01516#page=9) | Full $\gamma$ and anomalous matrix $\chi$ | The superconducting construction allows a nonlocal normal potential as well as a pair field. |
| G13, finite lattice SCDFT | Spin-summed site charges and full $\chi$ | Prescribe the hopping. Vary only the scalar site potentials and the complex pair field. |

The second construction reproduces the site charges automatically, but its normal field can change the hopping. In the spin-SCDFT formulation of [Linscheid, Sanna, Essenberger and Gross (2015), Sec. III](https://www-old.mpi-halle.mpg.de/mpi/publi/pdf/12407_15.pdf#page=2), the authors explicitly assume existence of the auxiliary system. The finite-temperature density–potential uniqueness argument alone does not establish that existence.

**The full matrix.** The [finite Fock-space inverse](../../QM/ManyBody/Pairing/StrictBounds.lean) gives exactly the particle–hole compatible matrices $0<G<I$. In any orthonormal natural basis, each occupation $p$ gives energy $\beta^{-1}\log((1-p)/p)$. The [proof](../../QM/ManyBody/Pairing/ThermalInverse.lean) handles repeated occupations, including $p=1/2$. Every faithful interacting state satisfies the strict bounds.

**Boundary.** The [ensemble range](../../QM/ManyBody/Pairing/EnsembleRange.lean) consists of all compatible $0\le G\le I$. They are limits of quadratic Gibbs data. The [exchange relation](../../QM/ManyBody/Pairing/Exchange.lean) $(1-p)b\rho=p\rho b$ for a natural mode survives the limit, including $p=0,1$.

**Prescribed hopping.** At each $\beta>0$ and fixed Hermitian hopping, the [image of the Gibbs map](../../DFT/Scope/Thermal.lean) is exactly the relative interior of the attainable data. Two source choices with the same data give Hamiltonians differing only by a scalar. The result allows noncommuting observables and redundant fields. Applied to charges and pairing, it leaves unmeasured normal coherences free.

Distinguish matching an interacting Gibbs state at the same temperature from matching the fixed ground-state data of G10 at every positive reference temperature. In the first problem the interacting Gibbs state already has full rank. In the second, G11 supplies a different full-rank state with the same measured data.

<a id="bose"></a>

## G14 · Total density and condensate amplitude

[Griffin’s formulation](https://arxiv.org/pdf/cond-mat/9511101#page=10) uses $n=\langle a^\dagger a\rangle$ and the complex amplitude $\Phi=\langle a\rangle$. Its condensate density is $|\Phi|^2$. A stable ideal mode with only a linear source has a coherent ground state and hence no depletion. Griffin discusses an auxiliary system retaining interaction terms to address this restriction.

The [number-basis calculation](../../QM/ManyBody/BoseMode.lean) starts with $H_s=\epsilon a^\dagger a-\eta a^\dagger-\bar\eta a$ on the untruncated one-mode Fock space, with $\epsilon>0$. For fixed $d=n-|\Phi|^2>0$, the [inverse at positive temperature](../../DFT/Lattice/Bridge/BoseMode.lean) is

$$
\epsilon=\beta^{-1}\log(1+1/d),\qquad \eta=\epsilon\Phi .
$$

The [coherent vectors](../../QM/ManyBody/Bose/Coherent.lean) span a dense subspace and determine a displacement unitary. Its [ladder actions](../../QM/ManyBody/Bose/Displacement.lean) prove the driven oscillator eigenvalue equation directly in the original coordinates. The Gibbs calculation sums the entire number ladder. Stable ground levels realize exactly zero depletion.

**Ground-state depletion with a pair source.** Allow a quadratic auxiliary form $Q(x)=\|(a-\Phi)x-t(a^\dagger-\bar\Phi)x\|^2$ on the [common ladder domain](../../QM/ManyBody/Bose/Domain.lean). Undoing the displacement leaves a [squeezed vacuum](../../QM/ManyBody/Bose/Squeezing.lean) with only even number components. For $0\le t<1$ the minimum is zero and the normalized minimizer is unique up to phase. It has amplitude $\Phi$ and $d=t^2/(1-t^2)$. The [inverse](../../DFT/Lattice/Bridge/BoseSqueezing.lean) is $t=\sqrt{d/(1+d)}$, so every pair with $n\ge|\Phi|^2$ is attainable. This enlarges the auxiliary Hamiltonian. The construction concerns one mode and leaves the many-mode interacting functional open.

<a id="cooling"></a>

## G15 · Cooling at fixed data

For G14 Lean proves that both the oscillator gap and source vanish on cooling at fixed depletion. For G11 with zero hopping, Lean proves the exact scaling $V_\beta=V_1/\beta$ modulo scalar shifts. A fixed nonzero hopping prevents this rescaling of the entire Hamiltonian. The [gap bound](../../DFT/Lattice/Bridge/PairingGap.lean) proves that the first spacing, counting multiplicity, is at most $C/\beta$ for any exact fit of fixed obstructed data. The [full spectral width](../../DFT/Lattice/Bridge/PairingWidth.lean) is at least $2|t|$, and at least one adjacent spacing is at least $2|t|/15$. For the fixed counterexample data an explicit upper bound on the width stays finite on cooling. The [quadratic reflection identity](../../QM/ManyBody/Pairing/Reflection.lean) pairs opposite energies about a common center. Every upper-half excitation costs at least $|t|$.

For [any convergent family of finite Gibbs states](../../QM/Finite/Ensemble/SpectralCooling.lean), order energies increasingly and limiting probabilities decreasingly. Then $\beta(E_i-E_0)$ tends to $\log(p_0/p_i)$ for $p_i>0$ and to infinity for $p_i=0$. Divergence in thermal units alone allows an energy to vanish more slowly than temperature. The [general bounds for the dimer](../../DFT/Lattice/Bridge/PairingSpectrum.lean) give $p_1>0$. The lowest and highest spacings coincide at every temperature and have the same finite scaled limit.

[Entropy selection](../../DFT/Scope/ThermalSelection.lean) gives a unique limiting state for any exact Gibbs fits to fixed interior expectation data. It maximizes entropy among the constrained internal-energy minimizers. For the [paired dimer](../../DFT/Lattice/Bridge/PairingSelection.lean) the three signs of the hopping select three distinct states. Only the zero-hopping state has full rank.

**Exactly four levels survive at nonzero hopping.** Write $r=\operatorname{sgn}(t)\sqrt{26}$. The [constrained minimum](../../DFT/Lattice/Bridge/Cooling/Optimum.lean) is $-4tq$, where $q$ has the sign of $t$ and $q^2+rq/10=1/225$. All minimizers have the same normal matrix. The onsite blocks are $(2/3)I_2,(5/6)I_2$ and the intersite block is $qI_2$. The [supporting inequality](../../DFT/Lattice/Bridge/Cooling/Dual.lean) allows arbitrary spin coherences in the competitors.

For $a=(1-\sqrt{1-4rq/5})/2$, the [generalized occupations](../../DFT/Lattice/Bridge/Cooling/Occupations.lean) are $0,a,1-a,1$, each twice. The [four nonzero probabilities](../../DFT/Lattice/Bridge/Cooling/Spectrum.lean) are $(1-a)^2,a(1-a),a(1-a),a^2$. Thus the first three excitation energies times $\beta$ tend to $L,L,2L$ with $L=\log((1-a)/a)$. Every higher excitation escapes in thermal units.

The [limiting generator](../../DFT/Lattice/Bridge/Cooling/Generator.lean) is fixed by commutation, particle–hole symmetry, the prescribed hopping and the vanishing product of the generator with the generalized density defect. Its two positive energies are both $\omega=12|t|/\sqrt{10}$. The [absolute excitations](../../DFT/Lattice/Bridge/Cooling/Absolute.lean) tend to $0,\omega,2\omega$ with multiplicities $4,8,4$. Both [site potentials and all three singlet coefficients](../../DFT/Lattice/Bridge/Cooling/Sources.lean) survive. The intersite coefficient tends to $t\sqrt{26/10}$ even at zero intersite anomalous density.

<a id="spontaneous"></a>

## G16 · Removing the symmetry-breaking source

**Proved for [finite fermion systems](../../QM/ManyBody/Pairing/Source.lean).** At fixed positive temperature and fixed Hermitian background the anomalous matrix determines the pair-source operator. For a number-conserving background the matrix is zero exactly at zero source and vanishes continuously on removal. Every nonzero source has strictly negative expectation in the coupled Gibbs state.

To study spontaneous order, fix the phase of a source, take the thermodynamic limit and then send the source amplitude to zero. Compare with the reverse order in a specified model. A [mean-field Bose gas](https://doi.org/10.1007/s11005-025-01996-z) offers a starting point. Track the physical source and the auxiliary field separately.


**Proved for a [single macroscopic ideal mode](../../DFT/Lattice/Bridge/BoseLimits.lean).** Fix positive inverse temperature and mean density $\rho$. Set the source to $\sqrt V\,h u$ with $|u|=1$ and adjust the gap $\epsilon>0$ to keep $\langle N\rangle=V\rho$. The equation

$$
\rho=(h/\epsilon)^2+\frac{1}{V(e^{\beta\epsilon}-1)}
$$

has exactly one solution for each $V>0$ and $h\ge0$. At fixed volume the amplitude per square root of volume vanishes as the field goes to zero. At fixed $h>0$ the gap is bounded below by $h/\sqrt\rho$, so the second term disappears as $V$ grows. Removing the field afterwards leaves the amplitude $u\sqrt\rho$.

The ordered endpoint has a stable ground representative but lies outside the finite-volume thermal range. For an interior target $z$ with $d=\rho-|z|^2>0$, the auxiliary intensive source $j_V$ and gap obey $Vj_V\to z/(\beta d)$ and $V\epsilon_V\to1/(\beta d)$.

**Proved with [dispersive shells](../../DFT/Lattice/Bridge/BoseDispersion.lean).** At volume $N^3$ add $j^2$ modes with energy $(j/N)^2$ for each $1\le j\le N$. This models a three-dimensional radial density of states with a fixed cutoff. The excited particles can hold a finite density

$$
0<\rho_c=\int_0^1\frac{x^2}{e^{\beta x^2}-1}\,dx\le\frac1\beta .
$$

Taking volume first and then removing the source gives coherent density $\max(\rho-\rho_c,0)$. Removing the source first always gives zero. The [general theorem](../../DFT/Lattice/Bridge/BoseCloud.lean) requires only pointwise convergence of the thermal densities at positive gap, with continuity, monotonicity and endpoint conditions. It also covers infinite critical density, where both orders give zero.

**Repulsive mode at fixed chemical potential.** At volume $V=k^2$ take occupations $0$ through $V^2$ and the interacting Hamiltonian

$$
H=\frac{N^2}{V}-\mu N-h\sqrt V(a+a^\dagger).
$$

For $\mu,\beta,h>0$, the [thermal amplitude](../../QM/ManyBody/Bose/Order.lean) $u=\langle a\rangle/\sqrt V$ tends to the root $x>\sqrt{\mu/2}$ of $x(2x^2-\mu)=h$. The number density tends to $x^2$. Sending $h$ to zero after that gives $u\to\sqrt{\mu/2}$. Removing it at any fixed volume gives zero. A [trial packet](../../QM/ManyBody/Bose/Packet.lean) of $k$ consecutive number states makes the energy estimate sharp.

The [fluctuation inequality](../../QM/ManyBody/Bose/Fluctuations.lean) gives $u\le\beta h(2d+1)$ for the total depletion $d=\langle N\rangle-Vu^2>0$. Hence the [unique stable ideal reference](../../DFT/Lattice/Bridge/BoseInteracting.lean) has intensive source $0\le j\le4h$ and gap $0<\epsilon\le8h/\sqrt{\mu/2}$ for sufficiently small $h$ and sufficiently large volume depending on $h$. Both auxiliary fields go to zero while the order parameter survives. The reference is untruncated. The interacting proof uses a single mode and a cutoff that grows faster than $V$.

## Bose representability beyond one mode

The common question with [SCDFT](#scdft) is which interacting data survive the constraints of a quadratic reference. Griffin’s variables are $n_i=\langle a_i^\dagger a_i\rangle$ and $\Phi_i=\langle a_i\rangle$. Keep these fixed throughout G17–G20. A pair field, when allowed, is an auxiliary degree of freedom. Prescribing the anomalous covariance as well would change the inverse problem.

<a id="bose-thermal"></a>

### G17 · Positive temperature on a finite lattice

Fix $\beta>0$ and a Hermitian hopping matrix $T$. On the full bosonic Fock space use

$$
H_s=a^\dagger h a-a^\dagger\eta-\eta^\dagger a,\qquad
h=T+\operatorname{diag}v>0 .
$$

Absorb the chemical potential into the real site potentials $v$. The source $\eta$ is complex. The finite-dimensional Gibbs theorem in [G13](#thermal) does not directly cover the infinite occupation ladder at each site.

**Proved in displaced normal coordinates.** The [thermal inverse](../../DFT/Lattice/Bridge/BoseLattice/Inverse.lean) gives exactly one pair $(v,\eta)$ if every $d_i>0$ and none otherwise. The [normal-mode proof](../../DFT/Lattice/Bridge/BoseLattice/Modes.lean) takes the displaced occupation states as given. It sums the product of geometric probabilities over all occupation vectors, proving normalization and the site expectations

$$
d_i=[f_\beta(h)]_{ii},\qquad f_\beta(x)=(e^{\beta x}-1)^{-1},\qquad \eta=h\Phi .
$$

This includes coupled sites. The proof uses no bound on occupation numbers. Constructing the multimode displacement as a unitary on the original Fock space remains a separate operator question.

The [diagonal inverse](../../ForMathlib/Analysis/Matrix/DiagonalInverse.lean) works for any continuous strictly decreasing $f$ on the real line. For $P'=-f$, minimize $\operatorname{Tr}P(h)+\sum_i d_i h_{ii}$. Two scalar tangents and Peierls' inequality bound the minimizing potentials. The [strict trace inequality](../../ForMathlib/Analysis/Matrix/SpectralTangent.lean) gives the stationarity condition and uniqueness. To handle the Bose pole, [extend the function](../../DFT/Lattice/Bridge/BoseLattice/Occupation.lean) linearly below an energy $\epsilon>0$ such that $f_\beta(\epsilon)=1+\sum_i d_i$. Each fitted mode occupation is at most the total depletion, so all mode energies lie above $\epsilon$.

<a id="bose-ground"></a>

### G18 · Zero temperature with and without pairing

Fix the Hermitian hopping $T$ and take $h=T+\operatorname{diag}v$. Use the site Hamiltonian

$$
H=a^\dagger h a+\tfrac12\sum_{ij}(\Delta_{ij}a_i^\dagger a_j^\dagger+\mathrm{h.c.})-a^\dagger\eta-\eta^\dagger a .
$$

The [ground-state range theorems](../../DFT/Lattice/Bridge/BoseLattice/Pairing.lean) use the energy form on the common ladder domain of $\ell^2(\mathbb N^\Lambda)$. The minimizer is unique up to phase. Both the potential and the complex source are adjustable.

| Pair field | Result for $d_i=n_i-\lvert\Phi_i\rvert^2$ |
|---|---|
| None, with $h>0$ | Exactly $d_i=0$ everywhere. The amplitude is $h^{-1}\eta$. |
| Fixed $\Delta=-I$, real hopping, $h>I$ | Exactly $d_i>0$ everywhere. The potential and linear source are unique. |
| Fixed $\Delta=-I$, four-site magnetic example, uniform $d$ | A unique ground state up to phase fits exactly for $0<d<1/3$. Ground ensembles also cover $d\ge1/3$. |
| Adjustable uniform strength, imaginary skew hopping | All uniform $d\ge0$ have a unique ground state up to phase. |
| Adjustable onsite pairing | Every strictly positive profile is attainable for real hopping. A zero forces cancellation among neighbouring fluctuations in the eigenstate setting below. |
| General symmetric | Exactly $d_i\ge0$ everywhere, including mixtures of zero and positive depletions at adjacent sites. |

**Proved for onsite pairing.** Let $b_i=a_i-\Phi_i$. In a normalized centered eigenstate on a common invariant domain, $d_i=\|b_i\psi\|^2=0$ implies $b_i\psi=0$. Applying $b_i$ twice to the eigenvalue equation eliminates the onsite pair field at $i$. Centering removes the remaining linear term there. The [cancellation theorem](../../DFT/Lattice/Bridge/BoseLattice/Neighbours.lean) gives

$$
\sum_{j\ne i} T_{ij}b_j\psi=0.
$$

On a coupled dimer this forces the other depletion to vanish. On a square with equal nonzero hopping and cyclic labels, $d_1=0$ implies $b_2\psi=-b_4\psi$, hence $d_2=d_4$. For example, take all $\Phi_i=1$ and $d=(0,1,1,2)$. These data occur in a product of displaced number states, but no eigenstate in the onsite class fits them. All four total densities are positive. The obstruction uses the boundary $d_1=0$.

The [Penz–van Leeuwen square](https://arxiv.org/abs/2106.15370) concerns nonuniqueness of the potential in number-conserving lattice DFT. Their cuboctahedron separates pure-state from ensemble representability. In the Bose example a prescribed hopping row constrains existence itself.

**How intersite pairing removes the obstruction.** Put $t_i=\sqrt{d_i/(1+d_i)}$ and $q_i=b_i-t_i b_i^\dagger$. The [product squeezed vacuum](../../DFT/Lattice/Bridge/BoseLattice/Vacuum.lean) is the only normalized joint zero of the $q_i$ up to phase. Each coefficient of a joint zero follows from lower occupations, even for an entangled competitor. The [positive form](../../DFT/Lattice/Bridge/BoseLattice/Ground.lean) $\sum_{ij}K_{ij}\langle q_i\psi,q_j\psi\rangle$ has exactly this minimum when $K>0$.

For $i\ne j$ choose the [weight matrix](../../DFT/Lattice/Bridge/BoseLattice/Kernel.lean) by

$$
K_{ij}=\frac{T_{ij}-t_i t_j\overline{T_{ij}}}{1-(t_i t_j)^2}.
$$

A large diagonal shift gives strict positivity. [Normal ordering](../../DFT/Lattice/Bridge/BoseLattice/Fields.lean) on the [common form domain](../../DFT/Lattice/Bridge/BoseLattice/Domain.lean) gives $h_{ij}=K_{ij}+t_i t_j K_{ji}$, $\Delta_{ij}=-(K_{ij}t_j+K_{ji}t_i)$ and $\eta=h\Phi+\Delta\bar\Phi$. Thus the hopping on every bond is preserved. On a real bond the formula reduces to $\Delta_{ij}=-T_{ij}(t_i+t_j)/(1+t_i t_j)$. In the square example, $\Delta_{12}=-T_{12}/\sqrt2$ and $\Delta_{14}=-T_{14}\sqrt{2/3}$ allow different depletions on the two neighbours. No anomalous covariance is prescribed.

**Cooling the unpaired thermal fit.** At fixed positive depletion let $D=\sum_i d_i$. Each site depletion is at most the largest mode occupation, which is at most $D$. The [gap bounds](../../DFT/Lattice/Bridge/BoseLattice/Cooling.lean) give, at every site,

$$
\log(1+1/D)\le\beta\lambda_{\min}(h)\le\log(1+1/d_i).
$$

The gap therefore closes linearly in temperature for arbitrary fixed finite hopping.

**Uniform onsite pairing in the interior.** For real symmetric hopping fix $\Delta=-I$ and require $h>I$ in these energy units. The [full ground-state inverse](../../DFT/Lattice/Bridge/BoseLattice/OnsiteRange.lean) gives exactly one pair $(v,\eta)$ for each strictly positive depletion profile and arbitrary complex $\Phi$. A zero depletion is impossible in this class. In particular, the square with equal real hopping admits every strictly positive depletion profile, however small the depletion at site 1. The uniqueness claim fixes the pair field.

For a real orthogonal eigenbasis $R$ of $h$, the same mode rotation preserves the uniform pair field. A mode with energy parameter $x>1$ has squeezed depletion $f(x)=(e^{2\operatorname{arcosh} x}-1)^{-1}$. The [spectral inverse](../../DFT/Lattice/Bridge/BoseLattice/UniformPair.lean) solves

$$
d_i=[f(h)]_{ii}=\sum_j |R_{ij}|^2 f(\lambda_j),\qquad \eta=h\Phi-\bar\Phi .
$$

The [many-body proof](../../DFT/Lattice/Bridge/BoseLattice/OnsiteInverse.lean) lifts $R$ to a unitary on the entire occupation space using [coherent vectors](../../DFT/Lattice/Bridge/BoseLattice/Coherent.lean). It transports [both ladder actions](../../DFT/Lattice/Bridge/BoseLattice/Rotation.lean) and the [energy form](../../DFT/Lattice/Bridge/BoseLattice/Transport.lean) in both directions. The [centered fluctuations](../../DFT/Lattice/Bridge/BoseLattice/Fluctuations.lean) of distinct modes are orthogonal, giving the site formula above. For any source the scalar equation $x a-\bar a=b$ has solution $a=(x b+\bar b)/(x^2-1)$, so every stable fit obeys these same equations.

**Removable phases.** Let $G$ be diagonal with entries $g_i$ of modulus one. If $T=GT_0G^\dagger$ with $T_0$ real symmetric, the [site phase transformation](../../DFT/Lattice/Bridge/BoseLattice/Rephase.lean) carries the real solution to the new hopping. The potential is unchanged, the amplitude and source acquire one factor $g_i$, and the onsite pair field becomes $\Delta_{ii}=-g_i^2$. The positive interior is covered when the pair phases can follow the hopping.

**A magnetic threshold in the interior.** Number the sites from one. The [four-site hopping](../../DFT/Lattice/Bridge/BoseLattice/FluxLattice.lean) is

$$
T=\frac{i}{4}\begin{pmatrix}
0&1&2&2\\
-1&0&2&-2\\
-2&-2&0&1\\
-2&2&-1&0
\end{pmatrix}.
$$

The loop product $T_{12}T_{23}T_{31}=i/16$ is invariant under site phases, so no choice makes the hopping real. Fix $\Delta=-I$. For any complex $\Phi$ and $n_i=|\Phi_i|^2+d$, the [exact range](../../DFT/Lattice/Bridge/BoseLattice/FluxRange.lean) for a unique ground state up to phase is **$0<d<1/3$**, even allowing independent site potentials and complex sources. For instance, $\Phi_i=1$ and $n_i=2$ on every site require degeneracy at this pairing.

To see where the threshold comes from, put $B=4T$, so $B^2=9I$. For $t=\sqrt{d/(1+d)}$ between zero and one half, the [positive weight](../../DFT/Lattice/Bridge/BoseLattice/FluxBranch.lean)

$$
K=\frac{I}{2t}+\frac{T}{1-t^2}
$$

gives the prescribed hopping and pairing with $v_i=(1+t^2)/(2t)$. At $t=1/2$, equivalently $d=1/3$, the weight becomes $I+B/3$ and develops zero modes. A squeezed product still minimizes at $h=T+5I/4$ and $\eta=h\Phi-\bar\Phi$. At this threshold a single ground vector fits, and every ground vector fitting the data has a second minimizer outside its phase orbit.

For $d>1/3$ the [zero modes](../../DFT/Lattice/Bridge/BoseLattice/FluxZero.lean) allow eight displacements $\Phi\pm r b_j$ at the same fields, with $b_j=3e_j-Be_j/3$ and $r^2=2(d-1/3)/5$. The [equal mixture](../../DFT/Lattice/Bridge/BoseLattice/Flux.lean) keeps $\Phi$ and adds $5r^2/2$ to the depletion. Changing the potential or source costs a linear function of the two measured quantities. The [variational comparison](../../DFT/Lattice/Bridge/BoseLattice/FluxEnsemble.lean) therefore forces all eight vectors to remain ground states of any reference fitting those averages at fixed hopping and pairing. Whether one degenerate ground vector can itself give those averages above threshold is open here.

**Changing the pair strength.** For any purely imaginary Hermitian hopping and any uniform $d\ge0$, take $K=T/(1-t^2)+rI$ with $r$ sufficiently large. This yields $h=T+r(1+t^2)I$ and $\Delta=-2rtI$. Thus [one adjustable uniform strength](../../DFT/Lattice/Bridge/BoseLattice/Imaginary.lean) suffices for a unique ground state up to phase, including on the magnetic example.

**Next tests.** Determine the pure ground-state range inside the degenerate subspace above threshold. For nonuniform positive depletion and magnetic hopping, distinguish varying one pair strength, varying onsite phases and allowing fully independent onsite fields. Classify boundary profiles and connect the invariant-domain eigenstate obstruction to the variational formulation.

<a id="bose-volume"></a>

### G19 · Growing lattices and spontaneous order

**Ideal gas proved in Lean.** Use a periodic cubic box of side $L$ with hopping $-1$ on each directed nearest-neighbour bond, $\beta>0$ and mean density $\rho>0$. Choose the phase of the physical source so its magnitude is $h\ge0$. With onsite coefficient $6+e$, the [Fourier calculation](../../DFT/Lattice/Bridge/BoseCubic/Fourier.lean) gives one-particle energies $e+\omega(k)$ with $\omega(k)=4\sum_{j=1}^3\sin^2(\pi k_j/L)$. The band minimum is $e$. The [finite number equation](../../DFT/Lattice/Bridge/BoseCubic/Box.lean) fixes it uniquely through

$$
\rho=(h/e)^2+D_L(e),\qquad D_L(e)=\frac{1}{L^3}\sum_k\frac{1}{\exp[\beta(e+\omega(k))]-1}.
$$

At every fixed $e>0$ the [bulk limit](../../DFT/Lattice/Bridge/BoseCubic/Limit.lean) is

$$
D(e)=\sum_{m=1}^\infty \exp(-m\beta e)
\left(\int_0^1\exp[-4m\beta\sin^2(\pi x)]\,dx\right)^3 .
$$

At zero gap the thermal zero mode gives a pole in every finite box. The bulk series has [finite positive saturation density](../../DFT/Lattice/Bridge/BoseCubic/Cloud.lean) $\rho_c=D(0)$. Each one-dimensional integral is bounded by a constant times $m^{-1/2}$ by [Gaussian comparison](../../DFT/Lattice/Bridge/BoseCubic/Heat.lean). Cubing gives a summable bound.

**Removing the source.** The [two limits](../../DFT/Lattice/Bridge/BoseCubic/Source.lean) separate the coherent amplitude $\Phi$ and the depletion $d=\rho-|\Phi|^2$.

| Order | Amplitude | Depletion |
|---|---|---|
| Source first, then volume | $0$ | $\rho$ |
| Volume first, then source | $\sqrt{\max(\rho-\rho_c,0)}$ | $\min(\rho,\rho_c)$ |

Here depletion includes any incoherent population of the lowest mode. Zero amplitude alone says nothing about whether that mode has macroscopic occupation. The [gap has a common limit](../../DFT/Lattice/Bridge/BoseCubic/Gap.lean) along every path with $L\to\infty$ and $h\to0^+$. Below saturation the limit solves $D(e)=\rho$ at positive $e$. At and above saturation it vanishes. Thus the closing gap alone cannot distinguish the two orders.

**Inverse fields.** For uniform data $(n_L,z_L)$ with $d_L=n_L-|z_L|^2>0$, solve $D_L(e_L)=d_L$. The [site inverse](../../DFT/Lattice/Bridge/BoseCubic/Sites.lean) gives $v_L=6+e_L$ and $\eta_L=e_L z_L$, uniquely even among nonuniform site fields. For the ideal gas this [recovers the physical source](../../DFT/Lattice/Bridge/BoseCubic/Inverse.lean). For data from any system with $d_L\to d$ and $z_L\to z$, the [limiting fields](../../DFT/Lattice/Bridge/BoseCubic/Targets.lean) satisfy

| Limiting depletion | Auxiliary gap | Auxiliary source |
|---|---|---|
| $d=0$ | Diverges | Depends on the amplitude and its rate of convergence |
| $0<d<\rho_c$ | Unique positive root of $D(e)=d$ | $e z$ |
| $d\ge\rho_c$ | Zero | Zero |

<a id="bose-repulsion"></a>

#### A repulsive gas whose auxiliary source survives

**What changes physically?** Repulsion limits how many particles the excited modes can hold. A coherent amplitude can then coexist with a depletion below the ideal saturation density. The ideal gas needs a positive gap to fit that depletion. At a positive gap it needs a linear source to maintain the amplitude.

**Model and scope.** Keep the same cubic hopping and use the following independent momentum factors, with $\omega(0)=0$.

$$
H=\frac{N_0^2}{V}-\mu N_0-h\sqrt V(a_0+a_0^\dagger)
  +\sum_{k\ne0}(\omega(k)-\mu)N_k,\qquad N_k\in\{0,1\}\quad(k\ne0).
$$

The hard constraint is infinite repulsion within each excited momentum mode. The interaction is nonlocal in site coordinates. The zero mode has the [G16 cutoff](../../QM/ManyBody/Bose/MeanField.lean) $V^2$, which grows with the box. We use $L=(j+1)^2$ and $V=L^3$, so the square root of the volume used in G16 is an integer. The Lean model defines the physical data from the Gibbs means of the independent factors. The ideal site inverse uses unrestricted Bose modes.

At $\beta>0$ the two allowed Boltzmann weights of an excited mode give

$$
B_L(\mu)=\frac1V\sum_{k\ne0}\frac{1}{1+\exp[\beta(\omega(k)-\mu)]}.
$$

The [limit](../../DFT/Lattice/Bridge/BoseCubic/Repulsive/Limit.lean) $B(\mu)$ is positive, continuous and nondecreasing. To see the [strict inequality](../../DFT/Lattice/Bridge/BoseCubic/Repulsive/Capacity.lean) $B(0)<\rho_c$, choose a positive gap $\delta$ so small that $(\exp(\beta\delta)-1)\exp(12\beta)<2$. Throughout the band $[0,12]$, the constrained occupation at $\mu=0$ is bounded above by the ideal Bose occupation at gap $\delta$. Hence $B(0)\le D(\delta)<\rho_c$.

**Fixed density.** Parametrize the prescribed mean density by $\rho=u/2+B(u)$ with $u>0$. At each sufficiently small positive physical source $h$, [finite boxes](../../DFT/Lattice/Bridge/BoseCubic/Repulsive/Finite.lean) of sufficiently large size admit chemical potentials in $[u/2,2u]$ matching $\rho$ exactly. The [volume limit](../../DFT/Lattice/Bridge/BoseCubic/Repulsive/Order.lean) is independent of that choice. With $\nu$ the bulk chemical potential and $x$ the real coherent amplitude, the [bulk equations](../../DFT/Lattice/Bridge/BoseCubic/Repulsive/Equation.lean) are

$$
x^2+B(\nu)=\rho,\qquad x(2x^2-\nu)=h .
$$

As $h\downarrow0$, $\nu\to u$ and $x\to\sqrt{u/2}$. For $B(u)<\rho_c$ let $e>0$ solve $D(e)=B(u)$. The two orders then give

| Order | Amplitude | Depletion | Ideal auxiliary source |
|---|---|---|---|
| [Volume first](../../DFT/Lattice/Bridge/BoseCubic/Repulsive/Inverse.lean) | $\sqrt{u/2}$ | $B(u)$ | $e\sqrt{u/2}>0$ |
| [Source first](../../DFT/Lattice/Bridge/BoseCubic/Repulsive/Removal.lean) | $0$ | $\rho$ | $0$ |

In the first order the site potential tends to $6+e$. In the second the limiting gap is the ideal one at total density $\rho$. For every $\beta>0$, the [density interval](../../DFT/Lattice/Bridge/BoseCubic/Repulsive/Densities.lean) where the positive auxiliary source is proved contains $\rho_c$ in its interior. Indeed, at the crossing $u/2+B(u)=\rho_c$ one already has $B(u)<\rho_c$, and the strict inequality persists nearby.

<a id="bose-local"></a>

#### Local Bose–Hubbard repulsion at low temperature

**In the cold regime the ideal auxiliary source vanishes.** Fix any onsite repulsion $U>0$ and filling $0<\rho<1$. Assume homogeneous stationary data with common real amplitude $z$. In hopping units let the physical source satisfy $|h|\le1$. The [local estimate](../../QM/ManyBody/Bose/Hubbard/Neighbourhood.lean) gives

$$
d=\rho-z^2\ \ge\ d_*(U,\rho)
=\left(\min\left\{\frac{\rho(1-\rho)}{16},
\frac{U[\rho(1-\rho)]^2}{8320}\right\}\right)^2>0.
$$

This lower bound is conservative. Its key feature is independence of the volume, chemical potential, temperature and local occupation cutoff $K\ge2$.

**Why depletion cannot vanish.** Split one site off from the remaining lattice. Its annihilator is $a$, its number operator is $n$, and the six neighbouring annihilators enter through $F=h+\sum_{j=1}^6 a_j$. The [Hamiltonian](../../QM/ManyBody/Bose/Hubbard/Neighbourhood.lean) takes the form

$$
H=\tfrac U2 n(n-1)-\mu n + W - a^\dagger F - F^\dagger a ,
$$

where $W$ acts on the rest of the lattice. This uses the hopping convention with zero diagonal. The bath may contain all the other onsite and hopping terms. Its correlations are unrestricted.

If $d$ is small, both $a$ and $F$ act almost like their means on the state. Let $p,b,c$ denote the real expectations of $P=|0\rangle\langle0|$, $Pa$ and $Pa^2$. Below unit filling, $p\ge1-\rho$. The [fluctuation bounds](../../QM/ManyBody/Bose/Hubbard/Transitions.lean) give $b\approx zp$ and $c\approx zb$ with errors at most $2\sqrt d$. Stationarity tested against $Pa$ and $Pa^2$ probes the energies $-\mu$ and $U-2\mu$. [Eliminating $\mu$](../../QM/ManyBody/Bose/Hubbard/Stationary.lean) gives $U|bc|\le520\sqrt d$. For small enough depletion both factors on the left are bounded away from zero. This proves the estimate, including for [Gibbs states](../../QM/ManyBody/Bose/Hubbard/Gibbs.lean) with the stated homogeneous data.

**What the ideal gas sees.** Its [critical density tends to zero](../../DFT/Lattice/Bridge/BoseCubic/Local/Cold.lean) on cooling. Once $\rho_c(\beta)\le d_*$ the depletion reaches or exceeds the saturation density. The fitted gap and auxiliary source [vanish in the volume limit](../../DFT/Lattice/Bridge/BoseCubic/Local/Source.lean), uniformly over colder temperatures and the allowed data. This requires no convergence of $z$ and holds along joint paths with $h\to0$. The [cutoff-first theorem](../../DFT/Lattice/Bridge/BoseCubic/Local/Limits.lean) also covers limits of finite local data and fillings tending to an interior value.

**Scope.** The proof takes homogeneous stationary data as input and uses the real part of each amplitude, with the physical amplitude assumed real. It does not construct an ordered thermodynamic phase or prove convergence of untruncated Gibbs states. The momentum model above has a density interval depending on temperature. The local result fixes the density as the temperature falls. Survival at intermediate temperature, at higher filling or with density tracking the critical density remains open.


<a id="bose-continuum"></a>

### G20 · Spatially varying continuum densities

**Thermal inverse on the unit ring.** Fix the kinetic operator $-\partial_x^2$, inverse temperature $\beta>0$ and a complex periodic $H^1$ amplitude $\Phi$. Allow a scalar potential $v$ including the chemical potential and a linear source $\eta$, both in periodic $H^{-1}$, with no pair field. In the [spectral and coherent formulation](../../DFT/Continuum/Torus/Bose/Source.lean), a unique stable pair of fields exists exactly when

$$
d=n-|\Phi|^2\quad\text{agrees almost everywhere with a periodic }H^1
\text{ function with }\min d>0.
$$

There is no fixed mass constraint. The [spectral sum](../../DFT/Continuum/Torus/Bose/Positive.lean) uses two identical spin channels of the one-particle ring Hamiltonian and counts depletion per channel. Each Bose weight dominates the corresponding Boltzmann weight. The positive minimum of the heat diagonal gives a positive minimum of $d$.

**Why the condition suffices.** Write $Z_v$ for the two-channel heat trace. Minimize

$$
2\langle v,d\rangle+\sum_{m=1}^\infty \frac{Z_v(m\beta)}{m\beta}.
$$

The [pressure series](../../DFT/Continuum/Torus/Bose/Pressure.lean) diverges if a single level reaches zero. [Bounded kinetic energy trials](../../DFT/Continuum/Torus/Bose/Compactness.lean) around $d/\int d$ give weak-star compact sublevels. For bounded potential variations the [quadratic errors](../../DFT/Continuum/Torus/Bose/Variation.lean) are summable. The [linear terms](../../DFT/Continuum/Torus/Bose/Slope.lean) sum to minus twice the spectral depletion tested against the variation. Hence the minimizer reproduces $d$. A [strict supporting inequality](../../DFT/Continuum/Torus/Bose/Order.lean) fixes $v$, including its constant part. The [scalar inverse](../../DFT/Continuum/Torus/Bose/Inverse.lean) is independent of the eigenbasis and every eigenvalue is at least $\beta^{-1}\log(1+1/(2\int d))$.

The [positive one-body form](../../DFT/Continuum/Torus/Bose/Coherent.lean) fixes the weak source $\eta=(-\partial_x^2+v)\Phi$. The prescribed amplitude uniquely minimizes the coherent energy with source term $-2\operatorname{Re}\langle\eta,\Phi\rangle$. These results take the Bose spectral occupations and coherent energy as the definition of the continuum reference. Deriving these conditions from a continuum Fock-space Gibbs state remains separate.

**A single node.** For $\Phi=1$ and $n=1+\sin^2(\pi x)$ the depletion is positive almost everywhere. Its continuous representative vanishes at one point of the ring. Even agreement almost everywhere is impossible.

**What happens to the inverse on a mesh?** At the $M$ cell centers $x_i=(i+1/2)/M$ prescribe $\phi_i=1/\sqrt M$ and $n_i=n(x_i)/M$. For the periodic second difference scaled by $M^2$, the [fit](../../DFT/Lattice/Bridge/BoseLattice/Grid.lean) exists uniquely for every $M$. The [heat bound](../../DFT/Lattice/Bridge/BoseLattice/HeatBound.lean) gives $M d_i\ge e^{-\beta\max v}$ for any real graph Laplacian. At the first midpoint, $M d_0\le(\pi/(2M))^2$. Hence

$$
\max_i v_i\ge\frac{2}{\beta}\log\frac{2M}{\pi},\qquad
\sqrt M\,\eta_i=v_i,\qquad
E_{\min}\ge\frac{\log 2}{\beta}.
$$

The gap estimate uses $\sum_i d_i\le1$. The fields diverge in maximum norm at fixed volume. That estimate alone leaves weaker modes of convergence open.

**Uniformly positive profiles.** Fix $d,\Phi\in H^1_{\rm per}$ with $0<2r\le d\le R$. Here we use $x_i=i/M$, $D_i=d(x_i)$, $\phi_i=\Phi(x_i)/\sqrt M$ and $n_i=(D_i+|\Phi(x_i)|^2)/M$. For every $M$ the [inverse](../../DFT/Lattice/Bridge/BoseLattice/DualBound.lean) exists uniquely and the gap is at least $\beta^{-1}\log(1+1/R)$.

The key [trace estimate](../../DFT/Lattice/Bridge/BoseLattice/TraceBound.lean) is independent of the mesh,

$$
\frac1M\sum_i v_i D_i \le \frac1M\sum_i D_i + \frac{2}{\beta^2}.
$$

Apply a [pointwise bound](../../DFT/Lattice/Bridge/BoseLattice/Dirichlet.lean) to the columns of the square root of the occupation matrix. Summing cancels the kinetic contribution to the thermal energy. Testing positivity on $\sqrt{D\pm rf}$ for bounded test profiles with bounded discrete gradient then controls the potential against $f$.

The [atomic potential](../../DFT/Continuum/Torus/Bose/Mesh.lean) and [rescaled source](../../DFT/Continuum/Torus/Bose/MeshSource.lean) are

$$
V_M=\frac1M\sum_i v_i\delta_{x_i},\qquad
S_M=\frac1M\sum_i\sqrt M\,\eta_i\delta_{x_i}.
$$

They are uniformly bounded in periodic $H^{-1}$. On every refining sequence a [common subsequence](../../DFT/Continuum/Torus/Bose/MeshLimit.lean) converges against all periodic $H^1$ tests. Each limit $v$ of the scalar fields satisfies $Q_v(g,g)\ge\beta^{-1}\log(1+1/R)\|g\|_2^2$. The [sampled Dirichlet forms](../../DFT/Continuum/Torus/Bose/MeshGradient.lean) converge on fixed $H^1$ tests. Hence whenever $V_M$ converges weak-star to $v$, [the source converges](../../DFT/Continuum/Torus/Bose/MeshResponse.lean) weak-star to $(-\partial_x^2+v)\Phi$.

**Strong compactness and the thermal tail.** Write $b_k=(e^{\beta E_k}-1)^{-1}$ for the mode occupations. If $K$ bounds the discrete Dirichlet energy of $D$, the [thermal energy estimate](../../DFT/Lattice/Bridge/BoseLattice/MeshEnergy.lean) gives

$$
\sum_k E_k b_k\le C=R+8/\beta^2+K/r,\qquad
\sum_{E_k>L} b_k\le C/L .
$$

Thus arbitrarily high modes carry arbitrarily little total depletion, uniformly in the grid. The [local balance](../../DFT/Lattice/Bridge/BoseLattice/MeshBalance.lean) also gives

$$
\sum_i\left|\frac{v_i D_i}{M}+\frac M2(2D_i-D_{i+1}-D_{i-1})\right|
\le 2C+K/r .
$$

The signed masses in this sum test against continuous functions with a uniform bound. Compactness of the periodic $H^1$ unit ball in the uniform topology after taking its closure gives [norm convergence of the balances](../../DFT/Continuum/Torus/Bose/MeshMeasure.lean) whenever $V_M$ converges weak-star. The [curvature term](../../DFT/Continuum/Torus/Bose/MeshKinetic.lean) converges in $H^{-1}$ independently. Subtract it and multiply by $1/d$ to obtain [strong subsequential convergence of both fitted fields](../../DFT/Continuum/Torus/Bose/MeshStrong.lean).

**Low modes.** Each [piecewise affine lift](../../DFT/Continuum/Torus/Bose/MeshLift.lean) has exactly the grid kinetic energy. With $\mu_M=M^{-1}\sum_i\delta_{x_i}$ the lifted grid eigenvalue equation reads $Q_{V_M}(u,g)=E_M\mu_M(ug)$ for all periodic $H^1$ tests. Since $\mu_M$ converges in $H^{-1}$ to Lebesgue measure, a [compactness argument](../../DFT/Continuum/Torus/Bose/MeshCompact.lean) applies to $V_M-E_M\mu_M$. Along a subsequence where $V_M\to v$ in norm and $E_M\to E$ is finite, [normalized real grid modes](../../DFT/Continuum/Torus/Bose/MeshModes.lean) have a further subsequence converging strongly in $H^1$ to a normalized eigenfunction at $E$.

**Recovery of all levels.** For a cutoff $L$ outside the continuum spectrum, the [number of grid energies below $L$](../../DFT/Continuum/Torus/Bose/MeshCount.lean) eventually equals the continuum count with multiplicities. The key is to view $Q_{V_M-L\mu_M}$ on periodic $H^1$. The lifted low modes give negative directions. Orthogonality to those modes at the nodes leaves a nonnegative form because affine interpolation minimizes the kinetic energy. [Stability of the negative index](../../DFT/Continuum/Torus/Bose/MeshIndex.lean) between two nearby continuum cutoffs proves the count. It follows that [every ordered level converges](../../DFT/Continuum/Torus/Bose/MeshLevels.lean).

**Identification of the density.** The uniform tail bound lets the [limiting trace](../../DFT/Continuum/Torus/Bose/MeshTrace.lean) retain the full mass $\int d$. Along a common subsequence the lifted grid modes converge to a [complete orthonormal family](../../DFT/Continuum/Torus/Bose/MeshBasis.lean) of real scalar orbitals $u_k$ with energies $\lambda_k$. Every finite sum of their local occupation contributions lies below $d$. The first energy moment controls the sum in $H^1$. Since the integrals agree, the [scalar density formula](../../DFT/Continuum/Torus/Bose/MeshDensity.lean) holds in periodic $H^1$ and at every point,

$$
d(x)=\sum_{k\ge0}\frac{u_k(x)^2}{\exp(\beta\lambda_k)-1}.
$$

**Full convergence.** Compare two complete scalar representations of the same $d$. The [overlap inequality](../../DFT/Continuum/Torus/Bose/MeshOverlap.lean) in both directions and strict decrease of Bose occupations force orbitals at different energies to be orthogonal across the representations. A positive common ground orbital then [fixes the potential](../../DFT/Continuum/Torus/Bose/MeshUnique.lean), including its constant part. Thus for exact fits on every refining sequence the [whole sequence converges](../../DFT/Continuum/Torus/Bose/MeshConvergence.lean),

$$
V_M\longrightarrow v,\qquad S_M\longrightarrow(-\partial_x^2+v)\Phi
\quad\text{in }H^{-1}_{\rm per}.
$$

The grid proof works directly with one scalar channel. The earlier continuum theorem uses a two-spin spectrum with the density divided by two. The formal equivalence of those two representations has not been proved here. The convergence theorem assumes a strictly positive minimum of $d$ and does not apply to the nodal example.

#### Thermal response in two and three dimensions

On the unit torus fix $c=1/(2m)>0$ and $\beta>0$. Write $E_p=g+c|2\pi p|^2$ and $b(x)=(e^{\beta x}-1)^{-1}$. Each prescribed **constant** depletion $d>0$ gives a [unique constant field](../../DFT/Continuum/Torus/Bose/BoxUniform.lean) $g>0$ through $\sum_p b(E_p)=d$. The zero mode drives the divergence as $g\downarrow0$ at fixed volume. The coherent amplitude may vary in space. The [source equation](../../DFT/Continuum/Torus/Bose/BoxInverse.lean) $\eta_p=E_p\Phi_p$ pairs arbitrary complex $H^1$ amplitudes with $H^{-1}$ sources. Thus a nonuniform total density is already possible when $n-|\Phi|^2$ is constant.

**Can a weak local field produce any given density wave?** For depletion the answer is yes at first order. Differentiate the occupation matrix in a finite plane-wave basis and sum its $(p,p-q)$ entries. The [limit of these derivatives](../../DFT/Continuum/Torus/Bose/BoxCutoff.lean) is

$$
\delta d_q=-\chi_q V_q,\qquad
\chi_q=\sum_p B(E_p,E_{p-q}),\qquad
B(x,y)=\frac{b(x)-b(y)}{y-x},\quad B(x,x)=\beta b(x)(1+b(x)).
$$

The [equal-energy value](../../DFT/Continuum/Torus/Bose/BoxWeight.lean) includes distinct momenta on the same energy shell. The $p=0$ term alone supplies the lower bound. The total occupation and its first energy moment give the upper bound. With [positive constants independent of the wavevector](../../DFT/Continuum/Torus/Bose/BoxResponse.lean),

$$
a\le (1+|2\pi q|^2)\chi_q\le A .
$$

Short waves therefore cost a potential proportional to the squared wavevector at fixed depletion amplitude. For every $V\in H^s$ the [finite derivatives converge strongly](../../DFT/Continuum/Torus/Bose/BoxLimit.lean) in $H^{s+2}$. The [inverse](../../DFT/Continuum/Torus/Bose/BoxInverse.lean) preserves reality and gives the exact range for any real $s$, including $L^2\to H^2$ and $H^{-1}\to H^1$.

#### Removing the cutoff in the nonlinear density

For a small real $L^2$ perturbation $V$ of the uniform field $g$, let $d_S(V)$ be the thermal depletion computed in a finite set $S$ of plane waves. Include both momenta in each matrix element. For

$$
L=\sum_p(1+|2\pi p|^2)^{-2},\qquad \|V\|_2\le\frac{\min(c,g)}{4\sqrt L},
$$

the [compressed Hamiltonian](../../DFT/Continuum/Torus/Bose/Nonlinear/Graph.lean) has a gap of at least $g/2$. This sufficient radius need not be optimal. A [weighted trace estimate](../../DFT/Continuum/Torus/Bose/Nonlinear/Spectrum.lean) bounds the [complete density in $H^2$](../../DFT/Continuum/Torus/Bose/Nonlinear/Density.lean) independently of $S$.

The useful comparison gas has Fourier coefficients $W_q=-|V_q|$. It costs the same $L^2$ norm. For nested cutoffs $S\subset T$, the [change at any wavevector](../../DFT/Continuum/Torus/Bose/Nonlinear/Exhaustion.lean) satisfies

$$
|d_T(V)_q-d_S(V)_q|\le \operatorname{Re}\big(d_T(W)_q-d_S(W)_q\big).
$$

The right side measures the contribution of paths through newly available plane waves. A common shift of the free diagonal makes the [heat kernel comparison](../../DFT/Continuum/Torus/Bose/Nonlinear/Heat.lean) termwise positive. The shift cancels before summing the [Bose series](../../DFT/Continuum/Torus/Bose/Nonlinear/Series.lean). This proves [strong convergence of the full density](../../DFT/Continuum/Torus/Bose/Nonlinear/Limit.lean) to a cutoff-independent $d(V)$ in $H^2$.

The same comparison bounds the [finite remainder](../../DFT/Continuum/Torus/Bose/Nonlinear/Remainder.lean). In the limit it gives the [continuum expansion](../../DFT/Continuum/Torus/Bose/Nonlinear/Expansion.lean)

$$
d(V)=d(0)+R(V)+N(V),\qquad R(V)_q=-\chi_q V_q,\qquad
\|N(V)\|_{H^2}\le K\|V\|_{L^2}^2.
$$

This identifies the linear term for the nonlinear limit itself. The continuum density here is defined by the plane-wave limit. An independent identification with an infinite-dimensional spectral construction is open.

#### Local representability for both Griffin variables

**Which data can we fit?** Choose any constant depletion $d_*>0$ and its uniform field $g$. Take any complex $H^1$ amplitude $\Phi$. In the periodic box in two or three dimensions, the [two-field inverse](../../DFT/Continuum/Torus/Bose/Nonlinear/Griffin.lean) works for

$$
n=|\Phi|^2+d_*+u,\qquad u\text{ real},\qquad \|u\|_{H^2}\le\delta .
$$

Here $\delta>0$ depends on the uniform gas and is independent of $\Phi$. For example, a strongly modulated amplitude can give a strongly modulated total density even at $u=0$. There is one [scalar field](../../DFT/Continuum/Torus/Bose/Nonlinear/LocalInverse.lean) $g+V$ inside the specified $L^2$ neighborhood and one complex [weak source](../../DFT/Continuum/Torus/Bose/Nonlinear/Coherent.lean) $\eta=(g-c\Delta)\Phi+V\Phi$ in $H^{-1}$. The fitted scalar field selects a unique amplitude for that source. The result uses the Fourier formulation and the full plane-wave limit at fixed volume.

**Why the inverse exists.** The [two-potential estimate](../../DFT/Continuum/Torus/Bose/Nonlinear/Variation.lean) gives

$$
\|N(V)-N(U)\|_{H^2}\le Kr\|V-U\|_2,\qquad
\max(\|V\|_2,\|U\|_2)\le r\le r_0 .
$$

The [joint comparison](../../DFT/Continuum/Torus/Bose/Nonlinear/JointDensity.lean) uses one auxiliary gas to control both perturbation series and their difference. Take $a>0$ with $\|R(V)\|_{H^2}\ge a\|V\|_2$. Choose $\rho\le r_0$ with $K\rho\le a/2$ and set $\delta=a\rho/2$. The [iteration](../../DFT/Continuum/Torus/Bose/Nonlinear/Estimate.lean)

$$
V_{j+1}=R^{-1}\big(u-N(V_j)\big)
$$

preserves the closed real $L^2$ ball of radius $\rho$ and contracts distances by a factor of at most $1/2$. The inverse is Lipschitz with constant $2/a$. The [weak product estimate](../../DFT/Continuum/Torus/Bose/Nonlinear/WeakProduct.lean) $\|V\Phi\|_{H^{-1}}\le\sqrt L\|V\|_2\|\Phi\|_{H^1}$ then controls the source.

**Scope.** This is local in depletion and scalar potential. Representability for arbitrary positive nonuniform depletion and uniqueness outside the fitted neighborhood are open. Identification of the plane-wave construction with an independent spectral formulation is also open.

<a id="bose-pairing-uv"></a>

#### Zero-temperature pairing at fixed volume

On the unit torus take a centered field and real standing waves, one cosine and one sine for each nonzero pair of opposite momenta. Put $E_p=g+c|2\pi p|^2$ with $c,g>0$. The pair term is $-\Delta_p(a_p^2+a_p^{\dagger 2})/2$. Suppose $0\le\Delta_p\le\kappa E_p$ with $\kappa<1$. The [frequency](../../DFT/Continuum/Torus/Bose/Pairing/Dispersion.lean) $\omega_p=\sqrt{E_p^2-\Delta_p^2}$ stays uniformly positive. The occupation and the bare energy minimum of one mode are

$$
d_p=\frac12\left(\frac{E_p}{\omega_p}-1\right),\qquad e_p=\frac{\omega_p-E_p}{2}.
$$

The [two criteria](../../DFT/Continuum/Torus/Bose/Pairing/Criterion.lean) answer different questions.

| Question | Necessary and sufficient condition |
|---|---|
| Does the joint vacuum exist in Fock space with finite depletion? | $\sum_p\Delta_p^2/E_p^2<\infty$ |
| Is the bare form bounded below with an attained minimum? | $\sum_p\Delta_p^2/E_p<\infty$ |

The second condition also characterizes finite expectation of the free Hamiltonian. For constant contact pairing $\Delta_p=\delta$ with $0<\delta<g$, the two criteria give [sharp dimension thresholds](../../DFT/Continuum/Torus/Bose/Pairing/Examples.lean).

| Dimension | Joint vacuum | Bare energy |
|---|---|---|
| 1 | Finite depletion | Finite minimum |
| 2 or 3 | Finite depletion | Unbounded below |
| 4 or higher | No normalized joint vacuum | Unbounded below |

In two and three dimensions the [cutoff vectors converge in Fock norm](../../QM/ManyBody/Bose/VacuumLimit.lean) even as their energies tend to $-\infty$. Subtracting $e_p$ **before** summing gives a [nonnegative form](../../QM/ManyBody/Bose/Minimum.lean) with the limiting vacuum as its unique ground state up to phase. Keeping the original energy and changing the pair field to the nonlocal multiplier $\Delta_p=\delta g/E_p$ also gives a unique ground state, now with finite bare energy.

**Prescribing depletion.** In dimensions one to three fix a shape $0\le w_p\le1$ with $w_0=1$. The [inverse](../../DFT/Continuum/Torus/Bose/Pairing/Inverse.lean) selects exactly one $0\le\delta<g$ for each finite $d=\sum_p d_p\ge0$ with $\Delta_p=\delta w_p$. The zero mode alone would reach $d$ at $\delta=g\sqrt{1-(2d+1)^{-2}}$, so this is an upper bound on the required strength. For the two even families above, the unit volume makes this total the uniform depletion. Uniqueness fixes the shape, $c$ and $g$. The proofs concern occupation sums and energy forms at fixed volume. General spatially varying kernels and the thermodynamic limit remain separate questions.

**Status.** The [local Bose–Hubbard test](#bose-local) completes the agreed sequence of four investigations. Further Bose questions are parked.
