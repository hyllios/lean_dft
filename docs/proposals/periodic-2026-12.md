# Proposal: periodic systems (D8–D10, F2, F5)

Status: **D8–D10 and F5 complete. F2 proved for the fixed-ring limits below.** Statements need approval before Lean work.

## Items

- **D8 ✅ Ground-state DFT on the ring.** One-particle density inversion and potential uniqueness hold for unit-mass periodic H¹ densities bounded away from zero. The many-particle kinetic and external-potential form estimates are proved, and periodic Slater trial states realize every density with a finite-kinetic-energy square root and mass N. Interacting ground-state ensemble v-representability holds for positive densities under the D8b form bound. Spinless noninteracting ground ensembles determine a unique mean-zero potential.
- **D9 ✅ Finite-temperature DFT on the ring.** For interacting spin-½ fermions the canonical Gibbs state uniquely minimizes the Helmholtz functional. Its densities are exactly the strictly positive periodic H¹ densities of mass N, with one representing potential modulo constants. [Density–potential correspondence](../../DFT/Continuum/Torus/Thermal/Correspondence.lean)
- **D10 ✅ Free fermion shells on unit tori.** For any nonnegative integer cutoff, filling all Fourier modes through that cutoff gives a minimizing determinant. Its energy is the sum of the occupied kinetic eigenvalues and its density equals the particle number everywhere. [Filled-shell theorem](../../QM/ManyBody/Torus/FilledShell.lean)
- **F2 · Limits.** On an M-site ring of circumference one, the discrete kinetic energy `4M² sin²(πk/M)` tends to `(2πk)²` for each fixed integer mode k as the mesh is refined. At fixed β > 0 the sum of all M Boltzmann weights also tends to the continuum heat trace. The [one-particle minimum and densities](#f2-continuous-potentials) converge for every continuous real period-one potential. The [interacting constrained search](#interacting-grid) also converges for continuous nonnegative interactions. The thermodynamic limit and the HK and Kohn–Sham limits remain open. [Fixed-mode theorem](../../QM/ManyBody/Torus/Ring/DiscreteKinetic.lean) · [Partition-function limit](../../QM/ManyBody/Torus/Ring/HeatTraceLimit.lean)
- **F5 ✅ Equilibrium persistent current.** For one spinless particle on the unit ring with `H(φ) = (−i∂ₓ − 2πφ)²`, the ground energy is `4π² minₘ (m − φ)²` and has period one. Between crossings the probability current is `−E₀′(φ)/(2π)`. At a half-integer flux the two minimizing plane waves have unit density and currents `−2π` and `2π`. [Ground energy and persistent current](../../QM/ManyBody/Torus/Ring/Flux.lean)

## Milestones and hypotheses

1. **D8a ✅ One particle, smooth positive density.** For a strictly positive period-one C² density with unit integral, `u = √ρ` and `v = u″/u` give a normalized ground state at energy zero. On the complex periodic H¹ form domain the energy is `∫ u² |(f/u)′|²`. It vanishes exactly for complex multiples of `u`. Any continuous potential with a periodic classical ground eigenstate of this density equals `v + E`, where `E` is its ground eigenvalue. [Lean proof](../../DFT/Continuum/Torus/GroundState/Inversion.lean)

   - **✅ Periodic H⁻¹ potentials and H¹ densities.** Every real periodic dual potential satisfies the infinitesimal form bound on complex H¹ orbitals. For a normalized density bounded away from zero, set `u = √ρ` and `b = u′/u`. The potential `b′ + b²` has ground energy zero and exactly the constant-phase multiples of `u` as normalized minimizers. Any periodic dual potential with a minimizing state of this density differs from it by the ground energy. [Form bound](../../DFT/Continuum/Torus/GroundState/DualForm.lean) · [Distributional formula](../../DFT/Continuum/Torus/GroundState/SobolevInversion.lean) · [Ground states and uniqueness](../../DFT/Continuum/Torus/GroundState/SobolevGroundState.lean)

2. **D8b ✅ Many-particle ensemble representability.** For Sutter et al.’s spin-½ fermions on the one-dimensional torus, target `ρ ∈ H¹` bounded away from zero with `∫ρ = N`. For a nonnegative Hermitian interaction with relative kinetic form bound below one, there is a representing scalar potential in `H⁻¹/ℝ` and a finite ground-state ensemble. The total spin-summed density has mass `N ‖Ψ‖²`, and its square root has kinetic energy at most the total kinetic energy. The external potential acts on this density with infinitesimal form bound uniformly in particle number. At every positive target density a mean-zero maximizer exists, and each maximizing potential admits a representing ensemble. [Lean form bound](../../DFT/Continuum/Torus/GroundState/ManyParticleForm.lean) · [Sutter et al.](https://arxiv.org/abs/2312.07225) · [General Lieb functional](../../DFT/Continuum/General/Lieb.lean)

   - **✅ Periodic fermionic trial states.** For every nonnegative mass-N density with periodic H¹ square root, the normalized all-spin-up Harriman determinant realizes that density. Its kinetic energy is bounded by a constant plus a multiple of the square-root kinetic energy, with both constants depending only on N. This supplies finite-energy competitors for the ensemble constrained search, including densities with zeros. [Lean proof](../../DFT/Continuum/Torus/GroundState/FermionicTrial.lean) · [Sutter et al., Theorem 7](https://arxiv.org/html/2312.07225v2#S3)

   - **✅ Dual attainment at positive densities.** For every nonnegative Hermitian interaction of relative kinetic form bound below one, the Lieb dual objective attains its maximum at every strictly positive mass-N periodic H¹ density. The potential pairs to zero with the constant one. The proof uses the periodic Slater competitors on a fixed-mass neighborhood and weak-star compactness on the dual of the mass-zero variations. It gives the supergradient inequality against every periodic H⁻¹ potential. [Lean proof](../../DFT/Continuum/Torus/GroundState/DualAttainment.lean) · [Local trial energies](../../DFT/Continuum/Torus/GroundState/LocalTrials.lean) · [Sutter et al., Theorem 15](https://arxiv.org/html/2312.07225v2#S5)

   - **✅ Ground-state ensemble realization.** At every maximizing potential the target equals a finite weighted sum of spin-summed ground-state densities in periodic H¹. Each constituent is normalized, antisymmetric, and attains the full interacting ground energy. Compactness of minimizing sequences and finite dimension of the ground space allow separation from the compact convex hull of ground-state densities, including at a degenerate ground energy. [Lean proof](../../DFT/Continuum/Torus/GroundState/Ensemble.lean) · [Minimizing sequences](../../DFT/Continuum/Torus/GroundState/MinimizingLimit.lean) · [Ground-state density hull](../../DFT/Continuum/Torus/GroundState/GroundDensityHull.lean)

3. **D8c ✅ Spinless Kohn–Sham theory.** Potential uniqueness modulo constants is proved for finite ground ensembles at every particle number, with unit circumference and kinetic operator −∑ⱼ∂ⱼ². The lowest real periodic orbital can always be chosen strictly positive. [Uniqueness](../../DFT/Continuum/Torus/GroundState/KohnShamUniqueness.lean) · [Ground orbital](../../DFT/Continuum/Torus/GroundState/OrbitalPositivity.lean)

   Every spinless ground-state density is bounded away from zero. Conversely, every strictly positive mass-N periodic H¹ density is the density of a finite ground ensemble for a unique mean-zero potential. The Lieb kinetic functional is finite near such a density along each fixed-mass H¹ variation and its Gâteaux derivative is the negative of that potential. [Positivity](../../DFT/Continuum/Torus/GroundState/PositiveDensity.lean) · [Characterization](../../DFT/Continuum/Torus/GroundState/SpinlessRepresentability.lean) · [Derivative](../../DFT/Continuum/Torus/GroundState/KineticDerivative.lean) · [Corso](https://arxiv.org/abs/2501.13513)

**D9 · Canonical finite-temperature DFT.** The three approved statements for fixed N ≥ 1 and β > 0 are in the [periodic blueprint](../../blueprint/src/chapters/ring_ground.tex). They use the spin-½ sector, real periodic H⁻¹ potentials, and the same interaction and kinetic convention as D8b. [Thermal ring theorem](https://arxiv.org/abs/2508.07784)

1. **D9a ✅ Heat trace.** The closed interacting form yields a self-adjoint Hamiltonian with compact resolvent. For any positive inverse temperature the trace of its heat operator is positive and bounded by the N-particle free comparison estimate, in any Hilbert basis. [Hamiltonian](../../DFT/Continuum/Torus/Thermal/Hamiltonian.lean) · [Heat trace](../../DFT/Continuum/Torus/Thermal/GibbsTrace.lean)
2. **D9b ✅ Gibbs variational principle.** The normalized Gibbs operator has finite mean kinetic energy and uniquely attains the Helmholtz minimum. The proof compares arbitrary orthonormal spectral mixtures, including those that do not commute with the Hamiltonian. [Minimum](../../DFT/Continuum/Torus/Thermal/Minimum.lean) · [Equality case](../../DFT/Continuum/Torus/Thermal/Uniqueness.lean)
3. **D9c ✅ Thermal density–potential correspondence.** A second-order partition bound for bounded test potentials identifies the density at each thermal dual maximum. Every strictly positive periodic H¹ density of mass N has a unique mean-zero representing potential. Its Gibbs state attains the constrained minimum, and the negative potential gives the derivative along fixed-mass variations. These densities exhaust the two-sided differentiability domain. [Partition estimate](../../DFT/Continuum/Torus/Thermal/PartitionResponse.lean) · [Correspondence](../../DFT/Continuum/Torus/Thermal/Correspondence.lean) · [Derivative domain](../../DFT/Continuum/Torus/Thermal/Derivative.lean)

**D10 · Square and cubic benchmarks.** At squared-radius cutoff one, the square has five particles and ground energy 16π², and the cube has seven particles and ground energy 24π². At partial filling the minimizing determinants occupy every mode below the cutoff and choose r of the g boundary modes, giving dimension C(g,r). Three particles on the square have ground energy 8π² and ground-space dimension six. [General theorem and benchmark values](../../QM/ManyBody/Torus/FilledShell.lean) · [Five square-torus modes](../../QM/ManyBody/Torus/Square/FilledShell.lean) · [Open-shell degeneracy](../../QM/ManyBody/Torus/OpenShell.lean)

<a id="f2-one-particle-limit"></a>

### F2 · One-particle energy and density ✅

Approved and proved on 2026-12-14. The [Lean theorem](../../QM/ManyBody/Torus/Ring/GroundLimit.lean)
and [blueprint proof](../../blueprint/src/chapters/qm_basic.tex#L368) use samples
$V(j/M)$ of the continuous periodic potential and the cyclic nearest-neighbour
difference with coefficient $M^2$. Normalize grid orbitals by
$M^{-1}\sum_j|f_j|^2=1$. If a matrix eigensolver returns $q$ with
$\sum_j|q_j|^2=1$, use $f=\sqrt M q$ and density $M|q_j|^2$.

Assume $u$ is a strictly positive normalized periodic $C^2$ solution of
$-u''+Vu=Eu$. The discrete minimum exists for every $M>0$ and tends to
$E$. For any tolerance, one mesh threshold works for all complex minimizers
and all grid sites in the comparison with $u(j/M)^2$.
The [periodic inversion theorem](../../DFT/Continuum/Torus/GroundState/Inversion.lean)
supplies examples from positive $C^2$ densities.

The [finite comparison](../../QM/ManyBody/Torus/Ring/GridComparison.lean)
bounds the energy error and the variation of the ratio $f_j/u(j/M)$
by the largest local energy error. The [consistency and quadrature lemmas](../../QM/ManyBody/Torus/Ring/GridConsistency.lean)
control that error and the mass of the sampled orbital.
The [interacting result](#interacting-grid) uses a separate compactness argument.

**Numerical check.** Write $c(x)=\cos(2\pi x)$. The positive normalized
orbital $u=(2+c)/\sqrt{9/2}$ solves the equation at energy $3$ for
$V=3-4\pi^2c/(2+c)$. The following values come from direct matrix
diagonalization. The density error is the largest absolute difference
from $u^2$ over the grid sites.

| Sites | Minimum energy | Maximum density error |
|---:|---:|---:|
| 8 | 2.7715904 | 3.836e-02 |
| 16 | 2.9434461 | 9.372e-03 |
| 32 | 2.9858958 | 2.330e-03 |
| 64 | 2.9964761 | 5.818e-04 |
| 128 | 2.9991192 | 1.454e-04 |
| 256 | 2.9997798 | 3.635e-05 |

<details>
<summary>Reproduce the finite-ring calculation with NumPy</summary>

```python
import numpy as np

for m in (8, 16, 32, 64, 128, 256):
    c = np.cos(2 * np.pi * np.arange(m) / m)
    u = (2 + c) / np.sqrt(4.5)
    v = 3 - 4 * np.pi**2 * c / (2 + c)
    d = np.eye(m) - np.roll(np.eye(m), 1, axis=1)
    H = m**2 * d.T @ d + np.diag(v)
    e, q = np.linalg.eigh(H)
    rho = m * np.abs(q[:, 0])**2
    print(m, f"{e[0]:.7f}", f"{np.max(np.abs(rho - u**2)):.3e}")
```

</details>

<a id="f2-continuous-potentials"></a>

### F2 · Every continuous periodic potential ✅

Approved and proved on 2026-12-14. The [Lean theorem](../../DFT/Continuum/Torus/GroundState/ContinuousPotential.lean)
and [blueprint proof](../../blueprint/src/chapters/ring_ground.tex#L44)
require only a continuous real period-one potential. They supply the
positive normalized periodic $C^2$ orbital and its energy. The discrete
minimum exists on every nonempty grid and converges to that energy. One
mesh threshold works for all sites and all complex minimizers in the
density estimate.

The [weak ground state](../../DFT/Continuum/Torus/GroundState/OrbitalPositivity.lean)
has a continuous periodic representative $p$. Testing the weak equation
with the constant function gives zero mean for $(V-E)p$. Its primitive is
therefore periodic. Subtract the mean of this primitive and integrate once
more, starting at $p(0)$. The resulting classical solution agrees with $p$
because their difference has zero derivative in $L^2$ and vanishes at zero.
This supplies the orbital required by the [grid comparison theorem](../../QM/ManyBody/Torus/Ring/GroundLimit.lean).

<a id="interacting-grid"></a>

### F2 · Interacting densities on the fixed ring ✅

The [constrained-search theorem](../../DFT/Continuum/Torus/Grid/Functional.lean)
uses $m=2b+1$ sites with kinetic operator the negative centered second
difference times $m^2$. The diagonal potential is any continuous
nonnegative function on the configuration torus. This includes sums
of continuous nonnegative pair potentials. Spin multiplicity and
particle number are arbitrary and fixed.

For an array $u_s(j)$ the normalization is
$m^{-N}\sum_{s,j}|u_s(j)|^2=1$. The [grid average](../../DFT/Continuum/Torus/Grid/Counting.lean)
equals the integral of the step extension. The one-body density sums
all coordinate marginals and is constant on each cell.
[Fourier interpolation](../../DFT/Continuum/Torus/Grid/Recovery.lean)
parametrizes every antisymmetric array, including its high modes.
The search costs $+\infty$ when the prescribed density is unattainable.

Every $L^1$-converging sequence of densities satisfies the lower bound.
Each continuum density admits an $L^1$-converging sequence attaining
the limiting cost. This allows the density to vary with the mesh.
The [inverse theorem](../formalization-log.md#mesh-inverse) gives weak-star
convergence under a uniform dual bound and gauge-fixed uniqueness.
For [singular repulsion](../formalization-log.md#singular-ring), monotone
continuous truncations admit a common cutoff schedule. For a finite
nonnegative sum of inverse distances it suffices to soften every
distance by $1/(b+1)$ on $2b+1$ sites. The thermodynamic limit
with interactions remains open.
