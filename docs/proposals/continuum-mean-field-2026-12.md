# Proposal: stability of matter and relativistic operators (E5 expanded, E7)

**Status.** Proposed on 2026-12-04. Every statement below is a draft and needs Miguel's approval before Lean work
(AGENTS §4). These are the slow, continuum items. They depend on Fourier analysis in ℝᵈ and on the operator theory
of E3, so they should run alongside the finite-dimensional tracks rather than instead of them.

| ID | Topic | First Lean milestone |
|---|---|---|
| E5a | Lieb–Thirring kinetic inequality | `Σᵢ ‖∇ᵢΨ‖² ≥ K_d ∫ ρ^{1+2/d}` for fermions, by Rumin's method |
| E5b | Thomas–Fermi theory | Existence, uniqueness, the TF equation and Teller's no-binding theorem |
| E5c | Lieb–Oxford bound | `E_xc ≥ -C ∫ ρ^{4/3}` with an explicit constant |
| E7 | Relativistic operators | Dirac–Coulomb self-adjointness and the order-`1/c²` Pauli reduction |

## Draft statements

- **E5a · Lieb–Thirring.** For antisymmetric normalized `Ψ ∈ H¹(ℝ^{dN})` with density `ρ`,
  `Σᵢ ‖∇ᵢΨ‖² ≥ K_d ∫ ρ^{1+2/d}`, with an explicit (non-sharp) constant. Rumin's proof splits the kinetic energy by a
  frequency threshold and uses only the Fourier transform and the Pauli bound `0 ≤ γ ≤ 1` on the one-body density
  matrix. That bound is proved in finite dimensions in B2 and needs a continuum version.
- **E5b · Thomas–Fermi.** For nuclear charges `Z_k > 0` at positions `R_k` and `0 < N ≤ Σ Z_k`, the TF functional
  `∫ c_TF ρ^{5/3} - Σ_k Z_k ∫ ρ/|r - R_k| + D(ρ, ρ)` has a unique minimizer with `∫ρ = N`. It satisfies the TF equation
  with a chemical potential `μ ≤ 0`, and `μ = 0` exactly at neutrality. Teller's theorem says the neutral molecular TF
  energy is strictly larger than the sum of the atomic energies (no binding). The proof is convex analysis in
  `L^{5/3} ∩ L¹`, following Lieb–Simon.
- **E5c · Lieb–Oxford.** For every normalized `N`-electron `Ψ` with density `ρ`,
  `⟨Ψ, W Ψ⟩ - D(ρ, ρ) ≥ -C ∫ ρ^{4/3}` with an explicit `C` (Lieb–Oxford give 1.68, later work 1.64). The first
  milestone is any explicit constant, through the Onsager electrostatic lemma.
- **E7 · Relativistic.** The Dirac operator `-ic α·∇ + c²β - ν/|x|` on `C₀^∞(ℝ³ \ {0}, ℂ⁴)` is essentially
  self-adjoint for `ν < c/2` by Kato–Rellich with Hardy's inequality, which are both already proved in E3. Reaching
  the classical range `ν < (√3/2) c` (about `Z < 118` in atomic units) needs a finer argument and is a second
  milestone. Separately, the Foldy–Wouthuysen transformation to order `1/c²` is a finite algebraic computation. It gives
  the Pauli Hamiltonian with the spin–orbit, Darwin and mass-velocity terms, which links to M1 (Kramers degeneracy with
  spin–orbit coupling).

## References

- M. Rumin, Duke Math. J. 160, 567 (2011). E. H. Lieb and W. Thirring, Phys. Rev. Lett. 35, 687 (1975).
- E. H. Lieb and B. Simon, Adv. Math. 23, 22 (1977). E. Teller, Rev. Mod. Phys. 34, 627 (1962).
- E. H. Lieb and S. Oxford, Int. J. Quantum Chem. 19, 427 (1981).
- B. Thaller, *The Dirac Equation*, Springer (1992). M. J. Esteban, M. Lewin and É. Séré, Bull. AMS 45, 535 (2008).
- E. H. Lieb and R. Seiringer, *The Stability of Matter in Quantum Mechanics*, Cambridge (2010).
