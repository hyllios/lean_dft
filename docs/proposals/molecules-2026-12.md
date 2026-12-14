# Proposal: molecules, Born–Oppenheimer surfaces and symmetry (M1–M4)

**Status.** Proposed on 2026-12-04. Miguel approved M1 on 2026-12-05. [Kramers degeneracy](../../QM/Finite/Kramers.lean) is proved.
Miguel approved the real two-level milestone of M2 on 2026-12-05.
The [Lean proof](../../QM/Finite/ConicalIntersection.lean) gives the energy levels, their crossing and the sign reversal on a circle.
Miguel approved the finite-dimensional M3 Hellmann–Feynman theorem for a continuous, uniformly
gapped eigenvalue branch of a C² self-adjoint Hamiltonian on 2026-12-05. The proof constructs a local
normalized C² eigenvector through any specified unit eigenvector, including in an isolated degenerate
eigenspace. The [atomic milestone of M4](../../QM/Schrodinger/HVZ/Virial.lean) is proved, including the spinless fermionic ground-state application.
Miguel approved the M2 closedness and local real double-crossing statements on 2026-12-14.
Miguel approved the remaining M2 statements, including the complex, global and transverse results, on 2026-12-14.
The [finite-dimensional analytic M3 theorem](../../QM/Finite/HellmannFeynman.lean) awaits human review.
Miguel approved the [continuum M3 force theorem](../../DFT/Continuum/Coulomb/MolecularForce.lean)
on 2026-12-14. Miguel approved the corrected sign and statements for the
[molecular virial theorem](../../DFT/Continuum/Coulomb/MolecularVirial.lean) on 2026-12-14.
Miguel approved the completed M4 results on 2026-12-14.

These items extend the molecular ground states of E4 and the adiabatic bound of G4 toward potential energy surfaces
and forces. M1–M2 and the first half of M3 are finite-dimensional and go in `QM/Finite`.
The spectral estimates and dilation identities are in `QM/Schrodinger`. The continuum M3 and M4
proofs use the density pairing in `DFT/Continuum/Coulomb`.

| ID | Topic | First Lean milestone |
|---|---|---|
| M1 | Kramers degeneracy | Even multiplicity under a time reversal with `Θ² = -1` |
| M2 | Non-crossing rule and conical intersections | Codimension of degeneracy and the Berry sign around an intersection ✅ |
| M3 | Hellmann–Feynman and analytic perturbation | Analytic simple eigenvalues and the electrostatic force theorem ✅ |
| M4 | Virial theorem | Atomic and molecular virial identities, including the energy split at equilibrium ✅ |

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
  The [higher-dimensional proof](../../QM/Finite/ConicalIntersection.lean) establishes closedness in both
  the real and complex cases. For an analytic real symmetric family at an eigenvalue of multiplicity
  exactly two, it gives two analytic equations for a repeated eigenvalue in a fixed energy interval.
  In an orthonormal basis of the double eigenspace, the derivatives are the diagonal difference and
  the off-diagonal entry of the restricted perturbation. If these are independent on two parameter
  directions, the crossing is isolated in those variables and depends analytically on the others.
  For a complex Hermitian family, the off-diagonal entry contributes its real and imaginary parts.
  When these and the diagonal difference are independent in three real controls, the theorem gives
  an isolated crossing in those controls and a local analytic graph of codimension three.
  The [global theorem](../../QM/Finite/Topology/Degeneracy.lean) covers the entire closed degeneracy
  set, including simultaneous and higher crossings, by finitely many analytic submanifolds of the
  stated codimension. The covering pieces can include operators with simple spectra. Lean constructs
  the changes of coordinates and verifies the dimension of each local linear subspace.
  The two-parameter statement uses a precise transversality hypothesis. If every repeated level at
  a parameter is a double with independent splitting derivatives, no other nearby parameter has
  a degeneracy at any energy. For a transverse two-level crossing, the local inverse of the splitting
  coordinates takes small circles to loops along which every continuous unit upper eigenvector
  reverses sign.
- **M3 · Hellmann–Feynman.** For a real-analytic Hermitian family `H(R)` on a finite-dimensional space and a simple
  eigenvalue `E(R₀)`, the eigenvalue and a normalized eigenvector are real-analytic near `R₀` (Rellich), and
  `∂E/∂R = ⟨ψ, (∂H/∂R) ψ⟩`. The [analytic eigenpair theorem](../../QM/Finite/HellmannFeynman.lean)
  constructs the branch through any chosen unit eigenvector and proves uniform spectral separation
  in a neighbourhood. The derivative formula holds in every direction of the real parameter space.
  The [continuum theorem](../../DFT/Continuum/Coulomb/MolecularForce.lean) treats $N\geq 1$
  spinless fermions at distinct nuclei with total charge greater than $N-1$. If the ground
  eigenvalue is simple at $R$, the total ground energy is Fréchet differentiable there.
  The force on each nucleus is the electrostatic force from the electron density and the
  other nuclei (Feynman 1939). Simplicity is needed only at $R$. The
  [gap estimate](../../QM/Schrodinger/Perturbation/Ground.lean) and
  [molecular form bound](../../DFT/Continuum/Coulomb/MolecularVariation.lean) show that
  keeping the state fixed changes the predicted energy by at most a quadratic error.
  A [uniform inverse-square bound](../../DFT/Continuum/Coulomb/CoulombField.lean)
  controls the moving Coulomb singularity in the remaining density integral.
- **M4 · Virial.** Every normalized eigenstate of the closed molecular Hamiltonian at distinct
  nuclear positions satisfies `2⟨T⟩ + ⟨V⟩ = Σ_k R_k·F_k`. Here `V` includes nuclear repulsion and
  `F_k` is the electrostatic force of the density and the other nuclei. The plus sign follows from
  the M3 convention `F = −∇E`. For simple bound spinless fermionic ground states under the
  M3 hypotheses, the right side equals `−DE(R)[R]` and vanishes at a local minimum.
  The [finite dilation proof](../../QM/Schrodinger/HVZ/Virial.lean) gives an off-diagonal identity
  within a degenerate atomic eigenspace. For molecules it gives a mixed potential difference
  quotient. The [molecular proof](../../DFT/Continuum/Coulomb/MolecularVirial.lean) controls this
  quotient by the M3 Hardy bound and identifies its limit for excited and degenerate states too.

## Order of work

M1 → M2 (2 × 2 first) → M3 finite-dimensional → M4 for atoms → M3 and M4 continuum with nuclear forces.

## References

- H. A. Kramers, Proc. Acad. Amsterdam 33, 959 (1930).
- J. von Neumann and E. Wigner, Phys. Z. 30, 467 (1929).
- H. C. Longuet-Higgins, Proc. R. Soc. A 344, 147 (1975).
- R. P. Feynman, Phys. Rev. 56, 340 (1939). J. C. Slater, J. Chem. Phys. 1, 687 (1933).
- F. Rellich, *Perturbation Theory of Eigenvalue Problems*, Gordon and Breach (1969).
