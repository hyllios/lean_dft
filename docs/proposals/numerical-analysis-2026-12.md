# Proposal: numerical analysis of electronic structure (N1–N3)

**Status.** Proposed on 2026-12-04. Miguel approved N2 on 2026-12-05.
The [Ritz monotonicity](../../QM/Finite/Galerkin/Ritz.lean), [quadratic ground-energy error](../../QM/Finite/Galerkin/GroundError.lean),
and [Temple and Kato–Temple enclosures](../../QM/Finite/Galerkin/Residual.lean) cover finite Hermitian Hamiltonians.
Miguel approved the optimal damping part of N1 on 2026-12-05. The Roothaan statement was approved on 2026-12-10, and completing N1 was pre-approved on 2026-12-11. N3 awaits approval.

Formal results about the algorithms that electronic-structure codes run are rare. These items bring the repository
closer to code developers. N1–N2 are finite-dimensional (`QM/ManyBody/SCF` and `QM/Finite/Galerkin`, both new). N3 uses
the Kato cusp results in `QM/Schrodinger/Kato`.

| ID | Topic | First Lean milestone |
|---|---|---|
| N1 | SCF convergence | Optimal damping has nonincreasing energies and stationary accumulation points. Roothaan descent and the accumulation-pair result are proved. The open step for parity convergence is analytic curve selection on the minimum-gradient locus. |
| N2 | Galerkin eigenvalue bounds | Monotone Ritz values, quadratic error, Temple and Kato lower bounds |
| N3 ★ | Basis convergence from the cusp | Plane-wave coefficient decay and cutoff convergence rate |

## Draft statements

- **N1 · SCF convergence.** Work with Hartree–Fock in the density-matrix form of B3, `E(D) = tr(hD) + ½ tr(G(D)D)`
  on rank-`N` orthogonal projectors `D`, with `V` positive semidefinite. The Roothaan map sends `D` to the aufbau
  projector of the Fock matrix `F(D) = h + G(D)`, and needs a uniform gap between the `N`th and `(N+1)`th eigenvalues
  along the iteration. Under that gap hypothesis, the functional `E(D, D') = tr(hD) + tr(hD') + tr(G(D)D')` drops by at least
  $\gamma\lVert D_{k+2}-D_k\rVert_{\mathrm{HS}}^2/2$ at each step. This makes the squared two-step
  differences summable. Levitt's gradient-inequality argument gives convergence of both parity subsequences.
  The spectral update relation is closed, including for empty or fully occupied bases.
  Every accumulation pair therefore satisfies both spectral updates with the original gap.
  Equal parity limits give full convergence to a fixed point.
  The Lean proof extends the energy to all matrix pairs using $p(X)=3X^2-2X^3$. At projectors
  the derivative of this polynomial retains only the occupied–virtual blocks. A one-variable
  gradient inequality, compact minimization on each absolute energy level, and the transfer along
  an analytic arc are formalized. It remains to construct such an arc in the minimum-gradient
  locus of the extended polynomial. [Gradient and arc theorems](../../ForMathlib/Analysis/Analytic/GradientInequality.lean)
  [Formalized implications](../../QM/ManyBody/SCF/Roothaan.lean) · [Blueprint statement](../../blueprint/src/chapters/qm_many_body.tex#L2299) · [Levitt, §5](https://doi.org/10.1051/m2an/2012008).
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
- **N3 ★ · Cusp and basis convergence.** On a periodic cell with one nucleus, a density of the form
  `ρ(r) = ρ(0)(1 - 2Z|r|) + O(|r|²)` near the nucleus, smooth elsewhere, has Fourier coefficients with
  `ρ̂(k) = 16π Z ρ(0) |k|⁻⁴ + o(|k|⁻⁴)` (convention `ρ̂(k) = ∫ e^{-ik·r} ρ`). An orbital with the same cusp has
  coefficients of order `|k|⁻⁴`, so truncating its plane-wave expansion at cutoff `K` leaves a kinetic-energy error of
  order `K⁻³`. The hydrogen ground state `e^{-Zr}` gives the model computation. The norms and the error term need
  checking before the statement is final. The longer-term target is Hill's partial-wave rate for the helium
  second-order energy. It would give the first formal proof of a basis-set convergence rate that quantum chemists use for extrapolation.

## Order of work

N2 (short, useful for certified numerics) → N1 → N3. N1 could become a short paper.

## References

- E. Cancès and C. Le Bris, ESAIM M2AN 34, 749 (2000). Int. J. Quantum Chem. 79, 82 (2000).
- A. Levitt, ESAIM M2AN 46, 1321 (2012).
- G. Temple, Proc. R. Soc. A 119, 276 (1928). T. Kato, J. Phys. Soc. Jpn. 4, 334 (1949).
- R. N. Hill, J. Chem. Phys. 83, 1173 (1985). W. Kutzelnigg, Theor. Chim. Acta 68, 445 (1985).
