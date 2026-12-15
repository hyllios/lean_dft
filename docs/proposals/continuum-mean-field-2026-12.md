# Proposal: stability of matter and relativistic operators (E5 expanded, E7)

**All three E5 milestones and both E7 targets are proved.** The continuum roadmap was pre-approved on 2026-12-15.

| ID | Topic | First Lean milestone |
|---|---|---|
| E5a ✅ | Lieb–Thirring kinetic inequality | `Σᵢ ‖∇ᵢΨ‖² ≥ K_d ∫ ρ^{1+2/d}` for fermions, by Rumin's method |
| E5b ✅ | Thomas–Fermi theory | Existence, uniqueness, the TF equation and Teller's no-binding theorem |
| E5c ✅ | Lieb–Oxford bound | `E_xc ≥ -C ∫ ρ^{4/3}` with an explicit constant |
| E7 ✅ | Relativistic operators | Dirac–Coulomb self-adjointness and the order-`1/c²` Pauli reduction |

## Statements

- **E5a ✅ Lieb–Thirring.** The [spinless fermionic theorem](../../QM/ManyBody/LiebThirring/Pauli.lean) starts with any normalized antisymmetric momentum wavefunction with finite squared frequency moment. If $V_d$ is the volume of the unit ball, then
  $$
  \sum_i\int |\xi_i|^2|\Psi|^2\ge\frac14(4V_d)^{-2/d}\int \rho^{1+2/d}.
  $$
  Multiply by $(2\pi)^2$ to use squared angular wave numbers. The [continuum exclusion proof](../../QM/ManyBody/LiebThirring/Contraction.lean) adjoins a test orbital and antisymmetrizes. The [Rumin estimate](../../QM/ManyBody/LiebThirring/Rumin.lean) then applies to the partial Fourier transform with all remaining momenta as spectators. The density integrates to the number of particles. No finite orbital expansion is required.
- **E5b ✅ Thomas–Fermi.** The [molecular theorem](../../DFT/Continuum/ThomasFermi/Charge.lean) covers positive kinetic prefactors, finitely many positive charges and $0<N\le\sum Z_k$. The functional
  \[
  c\int \rho^{5/3}-\int V\rho+D(\rho,\rho)
  \]
  has a unique minimizer up to null sets at the prescribed mass. The [relaxed proof](../../DFT/Continuum/ThomasFermi/Minimum.lean) controls $\rho^{5/6}$ in $L^2$. The [Euler equation](../../DFT/Continuum/ThomasFermi/Stationary.lean) gives the density as the positive part of the shifted screened potential raised to the $3/2$ power, with prefactor $(3/(5c))^{3/2}$. The [chemical potential](../../DFT/Continuum/ThomasFermi/Neutral.lean) is negative for positive ions and zero exactly at neutrality.
  [Teller’s theorem](../../DFT/Continuum/ThomasFermi/Teller.lean) compares any two nonempty groups of nuclei at disjoint sites. The [atomic corollary](../../DFT/Continuum/ThomasFermi/Atoms.lean) includes all nuclear pairs. Its strict inequality holds at every fixed configuration of distinct nuclei. The proof splits the molecular density into one isolated fragment and the excess, and bounds the kinetic cost of that split.
- **E5c ✅ Lieb–Oxford.** For every [normalized spinor](../../QM/ManyBody/LiebOxford/Wavefunction.lean) with $\int \rho^{4/3}<\infty$,
  $\langle W\rangle-D(\rho,\rho)\ge -(9/2)\int\rho^{4/3}$ when the interaction is finite.
  The [general inequality](../../QM/ManyBody/LiebOxford/Indirect.lean) covers arbitrary collision-free probability laws with the prescribed Gaussian averages, including infinite repulsion. The [Gaussian resolution](../../QM/ManyBody/LiebOxford/Gaussian.lean) gives an explicit, nonoptimal constant. Its key step is to use the variance for probes with mean occupancy above one and pair positivity for the rest.
- **E7 ✅ Relativistic.** The [Dirac operator](../../QM/Schrodinger/Dirac/Essential.lean) `-ic α·∇ + c²β - ν/|x|` on `C₀^∞(ℝ³ \ {0}, ℂ⁴)` is essentially
  self-adjoint for `2|ν| < c` by Hardy and Kato–Rellich. The [stronger theorem](../../QM/Schrodinger/Dirac/Coupling.lean)
  covers `4ν² < 3c²` with the same closure domain as the free operator. It follows
  from the [shifted Hardy–Dirac estimate](../../QM/Schrodinger/Dirac/Weighted.lean) and finite
  continuation in the charge. The angular argument uses the circle inequality on each
  coordinate orbit. The endpoint is excluded. For historical context see
  [Cassano, Pizzichillo and Vega, §1](https://arxiv.org/pdf/1810.01309).
  The [formal Foldy–Wouthuysen transformation](../../QM/Schrodinger/Dirac/Foldy.lean)
  intertwines both blocks through degree four in `1/(4c)` after division by `c²`.
  The [Schwartz-space Pauli Hamiltonian](../../QM/Schrodinger/Dirac/SchwartzPauli.lean)
  includes the spin–orbit, Darwin and mass–velocity terms through order `1/c²`
  for real smooth potentials of temperate growth. This is a coefficient calculation.
  A singular nuclear Darwin distribution and an operator remainder estimate are outside its scope.
  See also M1 (Kramers degeneracy with spin–orbit coupling).

## References

- M. Rumin, Duke Math. J. 160, 567 (2011). E. H. Lieb and W. Thirring, Phys. Rev. Lett. 35, 687 (1975).
- E. H. Lieb and B. Simon, Adv. Math. 23, 22 (1977). E. Teller, Rev. Mod. Phys. 34, 627 (1962).
- E. H. Lieb and S. Oxford, Int. J. Quantum Chem. 19, 427 (1981).
- B. Thaller, *The Dirac Equation*, Springer (1992). M. J. Esteban, M. Lewin and É. Séré, Bull. AMS 45, 535 (2008).
- E. H. Lieb and R. Seiringer, *The Stability of Matter in Quantum Mechanics*, Cambridge (2010).
