# Proposal: response theory and correlation energies (L1–L4)

**Status.** Proposed on 2026-12-04. Miguel approved L1 and L2 on 2026-12-04, and both are proved
([ACFD](../../DFT/Lattice/KohnSham/ACFD.lean), [fluctuation–dissipation](../../QM/Finite/ImaginaryResponse.lean),
[RPA = ring-CCD](../../QM/ManyBody/Response/RingRiccati.lean)). L1 is proved at zero temperature with nondegenerate
ground states. The thermal version remains open. In L2 the condition `‖T‖ < 1` is stated as `1 - T²` positive
definite, which is equivalent for symmetric `T`, and the uniqueness flagged "to be checked" holds.
Miguel approved the Casida milestone of L3 on 2026-12-05. The
[proof](../../QM/ManyBody/Response/RingRiccati.lean) gives an explicit linear equivalence on each
positive-frequency eigenspace. The Luttinger–Ward part of L4 was approved and proved on 2026-12-05.
The Sham–Schlüter and static response statements were also approved and proved on 2026-12-05, completing L4.
The Thouless milestone of L3 still needs approval. [Density equation](../../DFT/Lattice/KohnSham/ShamSchluter.lean) · [Response](../../DFT/Lattice/KohnSham/StaticResponse.lean) · [Stationarity](../../QM/Green/LuttingerWard.lean)

These items connect results that are already proved. They use D1's adiabatic connection and Hartree subtraction, C6's
fluctuation–dissipation and Kubo theorems, and C5's coupling expansion. Everything is finite-dimensional. L1 goes in
`DFT/Lattice/KohnSham`, L2–L3 in `QM/ManyBody/Response` (new), and L4 collects the D2 and C5 variational results.

| ID | Topic | First Lean milestone |
|---|---|---|
| L1 | ACFD theorem on the lattice | Correlation energy as a coupling and frequency integral of response functions |
| L2 | RPA equals ring coupled cluster | Plasmon formula equals ring-CCD energy via the Riccati equation |
| L3 | Casida equations and Thouless stability | Reduction of the RPA eigenproblem and the stability criterion |
| L4 | Sham–Schlüter and Luttinger–Ward | D2 density and static response equations and finite-grid C5 stationarity proved |

## Draft statements

- **L1 · ACFD.** Use D1's setting, a lattice density `ρ` that is ensemble-v-representable for every coupling
  `λ ∈ [0, 1]`, with the pair interaction `w` symmetric and zero on the diagonal. Let `χ_λ(iω)` be the density–density
  response of the coupling-`λ` system at fixed density. In the nondegenerate case its symmetric part has the Lehmann form
  `½(χ_λ(iω)_xy + χ_λ(iω)_yx) = -Σ_n 2Ω_n Re(⟨0|n̂_x|n⟩⟨n|n̂_y|0⟩)/(Ω_n² + ω²)`, which is all that enters below because
  `w` is symmetric. Then
  `E_c[ρ] = -(1/2π) ∫₀¹ dλ ∫₀^∞ dω Σ_xy w_xy (χ_λ(iω) - χ₀(iω))_xy`.
  The proof combines D1's covariance formula for `E_xc` with the zero-temperature fluctuation–dissipation identity
  `⟨δn_x δn_y⟩ = -(1/π) ∫₀^∞ χ(iω)_xy dω`, which reduces to `∫₀^∞ 2Ω/(Ω² + ω²) dω = π`. A thermal version replaces the
  frequency integral by the bosonic Matsubara sum `β⁻¹ Σ_n` using C4, and avoids any nondegeneracy hypothesis. Writing
  the thermal version first may be simpler.
- **L2 · RPA and ring-CCD.** Let `A` and `B` be real symmetric `m × m` matrices with `A + B ≻ 0` and `A - B ≻ 0`. Let
  `Ω₁, …, Ω_m > 0` be the square roots of the eigenvalues of `(A - B)^{1/2}(A + B)(A - B)^{1/2}`. Then the Riccati
  equation `B + AT + TA + TBT = 0` has exactly one symmetric solution with `‖T‖ < 1` (the stabilizing one, to be
  checked), and
  `½ tr(BT) = ½(Σ Ωᵢ - tr A)`. With `A, B` the direct-ring matrices of a closed-shell reference, the left side is the
  ring-CCD correlation energy and the right side the RPA plasmon formula (Scuseria–Henderson–Sorensen 2008).
- **L3 · Casida and Thouless.** Under the same positivity hypotheses, `ω` is a positive eigenvalue of the RPA problem
  `[[A, B], [-B, -A]] (X, Y) = ω (X, Y)` exactly when `ω²` is an eigenvalue of `(A - B)^{1/2}(A + B)(A - B)^{1/2}`
  (Casida's form), and `X ± Y` are recovered explicitly. For real orbital rotations around a Hartree–Fock stationary
  point, the second variation of `hfEnergy` is the quadratic form of `A + B` (and of `A - B` for imaginary rotations).
  So the solution is a local minimum under all unitary rotations exactly when `A + B ⪰ 0` and `A - B ⪰ 0` (Thouless).
- **L4 · Open items regrouped.** D2, the lattice Sham–Schlüter equation relating the Kohn–Sham and interacting response
  through `f_xc`, and the C5 Luttinger–Ward stationarity statement move under this track with their current wording.

## Order of work

L2 and L3 are pure matrix analysis and can start at once. L1 needs a short lemma connecting D1's covariance with C6's
response function. L4 follows L1.

## References

- D. C. Langreth and J. P. Perdew, Solid State Commun. 17, 1425 (1975), Phys. Rev. B 15, 2884 (1977).
- O. Gunnarsson and B. I. Lundqvist, Phys. Rev. B 13, 4274 (1976).
- G. E. Scuseria, T. M. Henderson and D. C. Sorensen, J. Chem. Phys. 129, 231101 (2008),
  https://doi.org/10.1063/1.3043729.
- M. E. Casida, in *Recent Advances in Density Functional Methods*, World Scientific (1995).
- D. J. Thouless, Nucl. Phys. 21, 225 (1960).
- L. J. Sham and M. Schlüter, Phys. Rev. Lett. 51, 1888 (1983).
