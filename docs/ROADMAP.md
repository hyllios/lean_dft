# Research roadmap

**Updated 2026-12-14.** The goal is to start from an electronic Hamiltonian, recover the density and a Kohn–Sham potential, and predict an observable with a proved error bound.

🟡 Partly proved · ⬜ Open · **Review** marks a draft awaiting approval.

See the [main results](MAIN_RESULTS.md) for checked declarations and the [formalization log](formalization-log.md) for completed milestones.

<a id="next"></a>
<a id="2-priorities"></a>

## What to do next

### N1 🟡 · Convergence of undamped self-consistent field iteration

Prove that a uniform occupied–virtual gap $\gamma>0$ forces the even and odd Roothaan iterates to converge to a fixed point or a two-cycle.

The [Roothaan reduction](../QM/ManyBody/SCF/RoothaanProjection.lean) leaves one general theorem to prove. Given a finite Boolean combination $P(x,t)$ of real polynomial inequalities, express $\exists t\in\mathbb R,\ P(x,t)$ as a finite Boolean combination of polynomial inequalities in $x$ alone. See the [scalar projection statement](../ForMathlib/Analysis/Polynomial/Projection.lean) and [numerical analysis plan](proposals/numerical-analysis-2026-12.md).

### F4 🟡 · Recovering a molecule from its density

Prove positivity at every nucleus for ground states in the antisymmetric sector. The [Wilson criterion](../DFT/Continuum/Coulomb/NuclearDensity.lean) requires one configuration per nucleus $R_k$ with an electron at $R_k$ and nonzero amplitude. [Taking the modulus](../DFT/Continuum/Coulomb/GroundModulus.lean) loses antisymmetry, so this step needs a different argument.

## Other open milestones

<a id="track-e"></a>
<a id="track-m"></a>

### 1. Molecules from their densities

| Item | Next milestone |
|---|---|
| E9 ⬜ · Two-electron Kohn–Sham inversion · **Review** | For positive normalized $u$ with controlled tails and Laplacian, prove the ground-state transform for density $2u^2$ and potential $\Delta u/(2u)$, with uniqueness up to a constant. Then treat a Coulomb cusp. [Periodic inversion](../DFT/Continuum/Torus/GroundState/Inversion.lean) · [Hydrogen density](../QM/Schrodinger/Kato/HydrogenCusp.lean) |
| E7 ⬜ · Relativistic Hamiltonians · **Review** | First prove Dirac–Coulomb self-adjointness at small coupling. Then derive the Pauli reduction through order $1/c^2$. [Continuum operator plan](proposals/continuum-mean-field-2026-12.md) |

**Pending review.** The [analytic eigenpair statement for M3](proposals/molecules-2026-12.md) awaits human review.

<a id="track-f"></a>

### 2. From finite systems to bulk matter and approximate functionals

| Item | Next milestone |
|---|---|
| F2 🟡 · Lattice-to-continuum limit | For the interacting density functional on a fixed ring, prove a lower bound under mesh refinement and construct a recovery sequence attaining that bound. [Periodic plan](proposals/periodic-2026-12.md) |
| E5 ⬜ · Stability and mean-field bounds · **Review** | Start with a fermionic Lieb–Thirring bound with an explicit constant. The remaining targets are Thomas–Fermi theory through Teller’s theorem and a Lieb–Oxford bound on the indirect interaction. [Mean-field plan](proposals/continuum-mean-field-2026-12.md) |
| F6 ⬜ · Local-density error bound · **Review** | Bound the interface energy of neutral cells by a sublinear function of volume. Use the resulting uniform-gas energy per volume for a slowly varying density, treating the direct Hartree term separately. [Localization kernels](../QM/ManyBody/Localization/Kernel.lean) · [Lewin, Lieb and Seiringer](https://arxiv.org/abs/1903.04046) |
| F7 ⬜ · Strong-coupling optimal transport · **Review** | For two electrons of density $\rho$, use the pair distribution with marginals $\rho/2$ to bound the scaled constrained search below. Construct a recovery sequence first for a smooth radial density, controlling its marginals, kinetic cost and fermionic symmetry. [Scaling](../DFT/Continuum/General/CoordinateScaling.lean) · [Two-electron transport](https://arxiv.org/abs/1104.0603) |

<a id="track-b"></a>
<a id="track-h"></a>
<a id="track-k"></a>
<a id="track-n"></a>

### 3. Exact benchmarks and calculations with error bounds

| Item | Next milestone |
|---|---|
| N3 ⬜ · Basis-set error · **Review** | Work out Fourier decay for the hydrogen orbital first. Specify the regularity needed to turn a nuclear cusp into a plane-wave cutoff error bound. [Numerical analysis plan](proposals/numerical-analysis-2026-12.md) |
| B7 ⬜ · Generalized Pauli constraints | For $N\ge3$, $2N\le d$ and $d\ge8$, relate the Schubert coefficients to flag incidence for necessity and construct vertex polynomials for sufficiency. [Reductions](proposals/pauli-constraints-2026-12.md) |

<a id="track-g"></a>
<a id="track-l"></a>

### 4. Response, quantum phases and additional density variables

| Item | Next milestone |
|---|---|
| P1 ⬜ · Noncollinear spin DFT · **Review** | Extend the rank-one spin-density estimate to smooth finite mixtures with a uniform lower eigenvalue bound. Rank loss and countable ensembles require a weak square-root chain rule and lower semicontinuity. [Spin-density identity](../QM/Finite/SpinDensity.lean) · [Scalar estimate](../DFT/Continuum/General/Weizsaecker.lean) |
| J5 ⬜ · Lattice Chern number · **Review** | For a smooth gapped two-band projector, bound the plaquette phase error against the Berry-curvature flux. An error below half a Chern unit forces the two integers to agree. [Finite-grid invariant](../QM/Finite/Topology/LatticeChern.lean) · [Band plan](proposals/bands-topology-2026-12.md) |
| G5 ⬜ · Electron–phonon vertex · **Review** | Specify the metallic scaling regime and bound the first Migdal vertex correction. [Superconductivity plan](proposals/superconductivity-2026-12.md) |
| G7i 🟡 · Weak-axis ordering scale | Prove $\beta_{1/4}(\Delta)=O(\log(1/\Delta))$ as $\Delta\downarrow0$ for the easy-axis XXZ model. The [current upper bound](../QM/ManyBody/Lattice/Order/Grouped/Threshold.lean) has an extra factor of $1/\Delta$. [Threshold definition](../QM/ManyBody/Lattice/Order/Scale.lean) |

## Working conventions

Miguel approves definitions and theorem statements in the blueprint before proof work begins. Keep one research-scale problem active alongside shorter benchmarks. Record completed work in the [formalization log](formalization-log.md) and retain shared proposals while they cover open items. Review upstream candidates and dependencies when Physlib releases change. [Contribution rules](AGENTS.md) · [Work locks](LOCKS.md) · [Build notes](../README.md#building)
