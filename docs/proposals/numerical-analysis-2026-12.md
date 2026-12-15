# Proposal: numerical analysis of electronic structure (N1–N3)

**Status.** Proposed on 2026-12-04. Miguel approved N2 on 2026-12-05.
The [Ritz monotonicity](../../QM/Finite/Galerkin/Ritz.lean), [quadratic ground-energy error](../../QM/Finite/Galerkin/GroundError.lean),
and [Temple and Kato–Temple enclosures](../../QM/Finite/Galerkin/Residual.lean) cover finite Hermitian Hamiltonians.
Miguel approved the optimal damping part of N1 on 2026-12-05. The Roothaan statement was approved on 2026-12-10, and completing N1 was pre-approved on 2026-12-11. N3 is covered by the roadmap approval of 2026-12-15.

Formal results about the algorithms that electronic-structure codes run are rare. These items bring the repository
closer to code developers. N1–N2 are finite-dimensional (`QM/ManyBody/SCF` and `QM/Finite/Galerkin`, both new). N3 uses
the Kato cusp results in `QM/Schrodinger/Kato`.

| ID | Topic | First Lean milestone |
|---|---|---|
| N1 | SCF convergence | Optimal damping has nonincreasing energies and stationary accumulation points. Uniformly gapped Roothaan iteration has summable two-step displacements and converges by parity. |
| N2 | Galerkin eigenvalue bounds | Monotone Ritz values, quadratic error, Temple and Kato lower bounds |
| N3 ★ | Basis convergence from the cusp | Plane-wave coefficient decay and cutoff convergence rate |

## Draft statements

- **N1 · SCF convergence.** Work with Hartree–Fock in the density-matrix form of B3, `E(D) = tr(hD) + ½ tr(G(D)D)`
  on rank-`N` orthogonal projectors `D`, with `V` positive semidefinite. The Roothaan map sends `D` to the aufbau
  projector of the Fock matrix `F(D) = h + G(D)`, and needs a uniform gap between the `N`th and `(N+1)`th eigenvalues
  along the iteration. Under that gap hypothesis, the functional `E(D, D') = tr(hD) + tr(hD') + tr(G(D)D')` drops by at least
  $\gamma\lVert D_{k+2}-D_k\rVert_{\mathrm{HS}}^2/2$ at each step. This makes the squared two-step
  differences summable. The level comparison proof below strengthens this to summability of the distances themselves.
  The spectral update relation is closed, including for empty or fully occupied bases.
  Every accumulation pair therefore satisfies both spectral updates with the original gap.
  Equal parity limits give full convergence to a fixed point.

  **Proved convergence criteria.** The [accumulation set](../../ForMathlib/Topology/ClusterSequence.lean)
  of even–odd pairs is connected, so countably many mutually updating pairs at the limiting energy suffice.
  Alternatively, at a single accumulation pair $(P,Q)$, let the local Fock variation from $P$ and $Q$
  be bounded by $L_P$ and $L_Q$ times the respective Hilbert–Schmidt distances.
  If $L_P L_Q\le\gamma^2$, the parity subsequences converge to $P,Q$.
  For a global bound $L<\gamma$ on rank-$N$ projectors, $P=Q$ and
  $\|D_k-P\|_{\rm HS}\le\gamma\|D_k-D_{k+1}\|_{\rm HS}/(\gamma-L)$.
  A [two-cycle](../../QM/ManyBody/SCF/RoothaanCycle.lean) with two particles and four orbitals
  attains $L=\gamma=1$. [Convergence and error bounds](../../QM/ManyBody/SCF/RoothaanConvergence.lean)

  **Direct comparison at different energies.** For $A\to B\to C$ fix $t=B_{\rm pair}(B,C)$
  and minimize $\|A-C\|_{\rm HS}$. The feasible triples are compact. Minimize each real
  coordinate in turn to break ties, defining a unique triple $z(t)$ at every attained energy.
  Set $z(t)=0$ elsewhere. For $E_k=B_{\rm pair}(D_k,D_{k+1})$ and $k\ge1$ put
  $d=\|D_k-D_{k+2}\|_{\rm HS}$ and $v=\|z(E_k)-z(E_{k+1})\|$ in the maximum product norm.
  Lean proves $\gamma d^2/2\le L(v+d)v$ for an interaction bound $L$, so
  $d\le\max(1,4L/\gamma)v$. This gives finite length whenever each coordinate is monotone
  in either direction just above the limiting energy. [Level comparison](../../QM/ManyBody/SCF/RoothaanLevels.lean)

  **Reduction to scalar projection.** The [polynomial encoding](../../QM/ManyBody/SCF/RoothaanProjection.lean)
  separates complex entries into real and imaginary parts. For the initial projector,
  Hermiticity and idempotence imply the two positivity conditions. A spectral update
  uses a free matrix satisfying both unitary equations, real eigenvalues, a real cutoff
  and a finite choice of occupied indices. The energy is polynomial, and comparing
  squared distances removes the square root. A competitor that improves the objective
  is an existential witness, so projection and complement express selection of minima.
  This also handles each tie and the zero value at unattained energies.

  **Scalar projection is proved.** The [Sturm–Tarski query](../../ForMathlib/Analysis/Polynomial/TarskiQuery.lean)
  counts signed real roots even when multiplicities change. Long division and sign queries
  branch on polynomial tests in the parameters. The [elimination theorem](../../ForMathlib/Analysis/Polynomial/Elimination.lean)
  tests the leftmost interval and the values at and just to the right of each boundary root.
  It supplies the polynomial sign tests in $x,u$ for both $f(x-u)\le f(x)$ and
  $f(x)\le f(x+u)$ for every selected coordinate $f$. The [scalar monotonicity theorem](../../ForMathlib/Analysis/Polynomial/Monotonicity.lean)
  gives the variation bound. This completes the uniform-gap argument.

  **Alternative via analytic curve selection.**
  The Lean proof extends the energy to all matrix pairs using $p(X)=3X^2-2X^3$. At projectors
  the derivative of this polynomial retains only the occupied–virtual blocks. A one-variable
  gradient inequality, compact minimization on each absolute energy level, and the transfer along
  an analytic arc are formalized. It remains to construct such an arc in the minimum-gradient
  locus of the extended polynomial. [Gradient and arc theorems](../../ForMathlib/Analysis/Analytic/GradientInequality.lean)
  [Formalized implications](../../QM/ManyBody/SCF/Roothaan.lean) · [Blueprint statement](../../blueprint/src/chapters/qm_many_body.tex#L3792) · [Levitt, §5](https://doi.org/10.1051/m2an/2012008).
  For the approved optimal damping milestone, the iterates are ensemble densities with
  `0 ≤ D ≤ I` and trace `N`. Each step minimizes the energy on the segment toward a projector minimizing the linear
  Fock energy. The energies are nonincreasing and every accumulation point satisfies the first-order inequality
  against all admissible densities, including when either minimization has ties. [Lean proof](../../QM/ManyBody/SCF/OptimalDamping.lean)
- **N2 · Galerkin bounds.** For a Hermitian `H` on a finite-dimensional space and subspaces `V₁ ⊆ V₂`, the `k`th Ritz
  value on `V₂` is at most the one on `V₁` and at least the `k`th eigenvalue (Cauchy interlacing, of which the Jacobi
  case is in `ForMathlib/LinearAlgebra/Matrix/Jacobi.lean`). If `ψ` is a normalized ground eigenvector with energy `λ₁`
  and `V` is nonzero, its lowest Ritz value satisfies `0 ≤ λ_V - λ₁ ≤ (λ_max - λ₁) dist(ψ, V)²`.
  Temple's inequality gives the certified lower bound `λ₁ ≥ ⟨H⟩ - (⟨H²⟩ - ⟨H⟩²)/(λ₂' - ⟨H⟩)` for any
  `λ₂'` with `⟨H⟩ < λ₂' ≤ λ₂`. Kato's bound gives the corresponding two-sided enclosure.
- **N3 ★ · Cusp and basis convergence.** The [hydrogenic calculation](../../QM/Schrodinger/Basis/HydrogenFourier.lean)
  gives the exact whole-space transforms of the orbital and density. Summing translated orbitals over the
  integer lattice gives their sampled Fourier coefficients on the unit cell. For an integrable periodic function
  with [weak bi-Laplacian](../../QM/Schrodinger/Basis/WeakCusp.lean) $c\delta_0+g$, $g\in L^1$,
  we prove $|k|^4\widehat f(k)\to c$. The density coefficient is $16\pi Z\rho(0)$ when the source has that strength.
  For $c\ne0$ the [discarded kinetic energy](../../QM/Schrodinger/Basis/Cutoff.lean) lies between positive multiples
  of $K^{-3}$ for large cubic cutoffs. The periodized hydrogenic orbital has these bounds for every integer $K\ge1$.
  The [variational error](../../QM/Schrodinger/Basis/Variational.lean) also has two-sided order $K^{-3}$
  for an isolated ground orbital under the stated gap, shift and form bounds. With a potential
  satisfying $|V(u)-V(v)|^2\le L M(u-v)(M(u)+T(u)+M(v)+T(v))$ and $V(0)=0$,
  the [ratio of the error to the kinetic tail](../../QM/Schrodinger/Basis/LeadingError.lean)
  tends to one for a unit-mass ground orbital. The potential includes the ground-energy shift.
  Verifying the hypotheses for specific periodic Coulomb Hamiltonians and deriving the weak identity
  for general molecular densities remain open.
  The longer-term target is Hill's partial-wave rate for the helium
  second-order energy. It would give the first formal proof of a basis-set convergence rate that quantum chemists use for extrapolation.

## Order of work

N2 (short, useful for certified numerics) → N1 → N3. N1 could become a short paper.

## References

- E. Cancès and C. Le Bris, ESAIM M2AN 34, 749 (2000). Int. J. Quantum Chem. 79, 82 (2000).
- A. Levitt, ESAIM M2AN 46, 1321 (2012).
- G. Temple, Proc. R. Soc. A 119, 276 (1928). T. Kato, J. Phys. Soc. Jpn. 4, 334 (1949).
- R. N. Hill, J. Chem. Phys. 83, 1173 (1985). W. Kutzelnigg, Theor. Chim. Acta 68, 445 (1985).
