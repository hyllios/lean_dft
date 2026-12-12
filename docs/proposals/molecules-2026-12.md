# Proposal: molecules, Born–Oppenheimer surfaces and symmetry (M1–M4)

**Status.** Proposed on 2026-12-04. Miguel approved M1 on 2026-12-05. [Kramers degeneracy](../../QM/Finite/Kramers.lean) is proved.
Miguel approved the real two-level milestone of M2 on 2026-12-05.
The [Lean proof](../../QM/Finite/ConicalIntersection.lean) gives the energy levels, their crossing and the sign reversal on a circle.
Miguel approved the finite-dimensional M3 Hellmann–Feynman theorem for a continuous, uniformly
gapped eigenvalue branch of a C² self-adjoint Hamiltonian on 2026-12-05. The proof constructs a local
normalized C² eigenvector through any specified unit eigenvector, including in an isolated degenerate
eigenspace. The [atomic milestone of M4](../../QM/Schrodinger/HVZ/Virial.lean) is proved, including the spinless fermionic ground-state application.
The general M2 statement, analytic simple eigenpairs and the M3–M4 continuum force statements remain open.
[Hellmann–Feynman proof](../../QM/Finite/HellmannFeynman.lean)

These items extend the molecular ground states of E4 and the adiabatic bound of G4 toward potential energy surfaces
and forces. M1–M2 and the first half of M3 are finite-dimensional and go in `QM/Finite`. The continuum halves of M3 and
M4 go in `QM/Schrodinger`.

| ID | Topic | First Lean milestone |
|---|---|---|
| M1 | Kramers degeneracy | Even multiplicity under a time reversal with `Θ² = -1` |
| M2 | Non-crossing rule and conical intersections | Codimension of degeneracy and the Berry sign around an intersection |
| M3 | Hellmann–Feynman and analytic perturbation | Analytic simple eigenvalues and the electrostatic force theorem |
| M4 | Virial theorem | `2⟨T⟩ = -⟨V⟩` for atomic eigenstates ✅ |

## Draft statements

- **M1 · Kramers.** Let `Θ` be an antiunitary operator on a finite-dimensional complex Hilbert space with `Θ² = -1`,
  and let `H` be self-adjoint with `ΘH = HΘ`. Then every eigenspace of `H` has even dimension. For `N` electrons with
  spin, the time reversal `Θ = (iσ_y)^{⊗N} K` satisfies `Θ² = (-1)^N`, so every level of a time-reversal-invariant
  Hamiltonian with odd `N` is evenly degenerate, including in the presence of spin–orbit coupling.
- **M2 · Non-crossing.** In the real vector space of real symmetric `n × n` matrices, the matrices with a repeated
  eigenvalue form a closed set contained in a finite union of submanifolds of codimension 2 (codimension 3 for complex
  Hermitian matrices). A two-parameter generic family therefore meets degeneracies at isolated points. Around a simple
  conical intersection of a real two-level family, the continuously transported real eigenvector returns with a sign
  change (Longuet-Higgins). A first milestone is the 2 × 2 statement, where the degeneracy set is exactly the
  intersection of two linear conditions.
- **M3 · Hellmann–Feynman.** For a real-analytic Hermitian family `H(R)` on a finite-dimensional space and a simple
  eigenvalue `E(R₀)`, the eigenvalue and a normalized eigenvector are real-analytic near `R₀` (Rellich), and
  `∂E/∂R = ⟨ψ, (∂H/∂R) ψ⟩`. The existing `contDiff_eigenproj` in `QM/Finite/Riesz.lean` already gives the smooth
  eigenprojection. In the continuum, for the E4 molecular ground state with a simple ground energy, the force on
  nucleus `k` is the classical electrostatic force of the electron density and the other nuclei (Feynman 1939). This
  half needs differentiability of the ground energy in the nuclear positions and is the harder part.
- **M4 · Virial.** For an eigenfunction `ψ` in the domain of the molecular Hamiltonian at nuclear positions `R`,
  `2⟨T⟩ + ⟨V⟩ = -Σ_k R_k·F_k`, where `F_k` is the Hellmann–Feynman force of M3. At an equilibrium geometry and for
  atoms, `2⟨T⟩ = -⟨V⟩`. The atomic proof establishes dilation invariance of the closed domain
  by graph approximation. It subtracts the two eigenvalue identities at finite scale before taking the limit.
  This also proves the off-diagonal identity within a degenerate eigenspace. The moving-nuclei case needs
  additional control of the translated Coulomb singularities.

## Order of work

M1 → M2 (2 × 2 first) → M3 finite-dimensional → M4 for atoms → M3 and M4 continuum with nuclear forces.

## References

- H. A. Kramers, Proc. Acad. Amsterdam 33, 959 (1930).
- J. von Neumann and E. Wigner, Phys. Z. 30, 467 (1929).
- H. C. Longuet-Higgins, Proc. R. Soc. A 344, 147 (1975).
- R. P. Feynman, Phys. Rev. 56, 340 (1939). J. C. Slater, J. Chem. Phys. 1, 687 (1933).
- F. Rellich, *Perturbation Theory of Eigenvalue Problems*, Gordon and Breach (1969).
