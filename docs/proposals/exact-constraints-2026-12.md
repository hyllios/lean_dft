# Proposal: exact constraints of density-functional theory (I1–I5)

**Status.** Proposed on 2026-12-04. Miguel approved I2 on 2026-12-05.
Its [proof](../../DFT/Lattice/KohnSham/AdiabaticConnection.lean) covers arbitrary minimizing ensembles.
Miguel approved the Janak occupation derivative of I1 on 2026-12-05.
The [Lean proof](../../DFT/Lattice/KohnSham/Janak.lean) covers complex orbitals that relax along a differentiable
path and only assumes the eigenvalue equations at the evaluation point. Miguel approved I3 for collinear lattice quasi-free states on 2026-12-05.
The [spin-scaling theorem](../../DFT/Lattice/KohnSham/SpinScaling.lean) uses the interaction expectation minus Hartree energy and allows fractional occupations. The I1 gap decomposition, I4 and I5 remain drafts.

Modern functionals such as SCAN are built from exact constraints. The repository already has the lattice machinery
they rest on, including the adiabatic connection, Hartree subtraction and fractional particle number (D1), and the
general Lieb functional (`DFT/Continuum/General/Lieb.lean`). Lattice items go in `DFT/Lattice/KohnSham`, continuum items
in `DFT/Continuum/General` or a new `DFT/Continuum/Scaling`.

| ID | Topic | Setting | First Lean milestone |
|---|---|---|---|
| I1 | Janak's theorem and the derivative discontinuity | lattice | `∂E/∂nᵢ = εᵢ` and the gap decomposition |
| I2 | Signs of correlation components | lattice | `T_c ≥ 0`, `E_c ≤ 0`, `U_c ≤ E_c` |
| I3 | Spin scaling of exchange | lattice | Oliver–Perdew relation |
| I4 | Uniform coordinate scaling | ℝᵈ | Scaling of `T_s`, `E_x`, and the Levy–Perdew inequalities for `E_c` |
| I5 | Von Weizsäcker bound | ℝᵈ | Hoffmann-Ostenhof inequality `T[Ψ] ≥ T_W[√ρ]` |

## Draft statements

- **I1 · Janak and the gap.** Let the Hartree–exchange–correlation energy be C¹ on lattice densities. Consider the
  Kohn–Sham energy with fractional occupations `E(n, φ) = Σ nᵢ ⟨φᵢ, T φᵢ⟩ + ⟨v, ρ⟩ + E_Hxc[ρ]`,
  `ρ = Σ nᵢ |φᵢ|²`. Along any differentiable family of self-consistent orthonormal orbitals `φ(n)`,
  `∂E/∂nᵢ = εᵢ`. The differentiable family is a hypothesis, since the implicit-function step is a separate question.
  With D1's piecewise-linear `E(N)`, define `I = E(N-1) - E(N)` and `A = E(N) - E(N+1)`. Then
  `I - A = (ε_{N+1} - ε_N) + Δ_xc`, where `Δ_xc` is the jump of the one-sided derivatives of `E_xc` along the
  ensemble densities at integer `N`. The precise one-sided derivatives must be fixed with the potential gauge
  (constants) in mind. On a finite lattice the asymptotic-decay route to `ε_HOMO = -I` is not available, so this item
  works through the ensemble directly.
- **I2 · Signs.** At an ensemble-v-representable density `ρ` with noninteracting ensemble `Γ_s` and interacting ensemble
  `Γ`, set `T_c = tr(Γ T) - tr(Γ_s T)` and `U_c = tr(Γ W) - tr(Γ_s W)`, where `tr(Γ_s W) = E_H + E_x` defines `E_x`.
  Then `T_c ≥ 0`, `E_c = T_c + U_c ≤ 0` and `U_c ≤ E_c`. These follow from the two constrained minimizations, which D1
  already uses.
- **I3 · Spin scaling (proved).** For a collinear quasi-free state with spin blocks `A` and `B`, define exchange
  as the expectation of the spin-independent pair interaction between distinct sites minus the Hartree energy.
  Wick's formula gives `E_x(A,B) = (E_x(A,A) + E_x(B,B))/2`. Each duplicated block describes an unpolarized
  state with twice the density of that spin channel. [Lean proof](../../DFT/Lattice/KohnSham/SpinScaling.lean)
- **I4 · Coordinate scaling.** For N particles in ℝᵈ with Coulomb or homogeneous interaction of degree `-1`, and
  `ρ_γ(r) = γᵈ ρ(γr)`,
  1. `T_s[ρ_γ] = γ² T_s[ρ]` and `E_x[ρ_γ] = γ E_x[ρ]`,
  2. `E_c[ρ_γ] > γ E_c[ρ]` for `γ > 1` and `E_c[ρ_γ] < γ E_c[ρ]` for `γ < 1` (Levy–Perdew 1985), with the strictness
     to be checked against the hypotheses,
  3. `F^λ[ρ] = λ² F[ρ_{1/λ}]`, which links coupling-constant and coordinate scaling.
  The first step is a dilation operator on the N-particle space that preserves normalization and maps the form domain
  of `-Δ` to itself. This needs a quick feasibility check against the current `DFT/Continuum/General` setting.
- **I5 · Von Weizsäcker.** For normalized `Ψ ∈ H¹(ℝ^{dN})` with one-particle density `ρ`,
  `Σᵢ ‖∇ᵢΨ‖² ≥ ‖∇√ρ‖²`. The proof uses Cauchy–Schwarz on `∇ρ = 2 Re ∫ Ψ̄ ∇Ψ`. The line-interval version in
  `DFT/Continuum/Line/GroundState/KohnSham/Neumann/Kinetic.lean` is the model to follow.

## Order of work

I2 → I1 on the lattice. I3 needs only the definitions of I2. I5 is self-contained continuum analysis. I4 comes last.

## References

- J. F. Janak, Phys. Rev. B 18, 7165 (1978), https://doi.org/10.1103/PhysRevB.18.7165.
- J. P. Perdew and M. Levy, Phys. Rev. Lett. 51, 1884 (1983). L. J. Sham and M. Schlüter, ibid. 1888.
- G. L. Oliver and J. P. Perdew, Phys. Rev. A 20, 397 (1979).
- M. Levy and J. P. Perdew, Phys. Rev. A 32, 2010 (1985), https://doi.org/10.1103/PhysRevA.32.2010.
- M. Hoffmann-Ostenhof and T. Hoffmann-Ostenhof, Phys. Rev. A 16, 1782 (1977).
- J. Sun, A. Ruzsinszky and J. P. Perdew, Phys. Rev. Lett. 115, 036402 (2015) (the SCAN constraints).
