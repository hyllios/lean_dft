# Proposal: wavefunction methods in a finite basis (H1–H6)

**Status.** Proposed on 2026-12-04. Miguel approved H1–H4 on 2026-12-05, and all four are proved
([Slater–Condon](../../QM/ManyBody/Wavefunction/SlaterCondon.lean), [Brillouin](../../QM/ManyBody/Wavefunction/Brillouin.lean),
[CC = FCI](../../QM/ManyBody/Wavefunction/Exponential.lean), [size consistency](../../QM/ManyBody/Wavefunction/SizeConsistency.lean)).
The [four-electron CID proof](../../QM/ManyBody/Wavefunction/TwoDimerCID.lean) also identifies the reduced matrices inside the full Fock space.
H5 is proved for [canonical MP2](../../QM/ManyBody/Wavefunction/MP2.lean) and the [zero-temperature free-energy coefficients](../../QM/Finite/ThermalPerturbation.lean). H6 proves the thermal expansion, its finiteness criterion and both examples. The [lowest-branch formula](../../QM/Finite/DegenerateGroundEnergy.lean) and [agreement criterion](../../QM/Finite/ThermalGroundAgreement.lean) are proved in adapted coordinates.

Quantum chemistry's wavefunction hierarchy (configuration interaction, coupled cluster, Møller–Plesset) is absent from
the repository. Everything here lives in a finite one-particle basis, so it is fast work on top of the Fock space and
CAR algebra (B1), Slater determinants (A5) and Hartree–Fock (B3). Home folder `QM/ManyBody/Wavefunction` (new), namespace
`QM.ManyBody`.

| ID | Topic | First Lean milestone |
|---|---|---|
| H1 | Slater–Condon rules | Matrix elements of one- and two-body operators between determinants |
| H2 | Brillouin's theorem | Vanishing singles coupling at a Hartree–Fock stationary point |
| H3 | Exponential ansatz | Bijection between intermediately normalized states and excitation operators |
| H4 | Size consistency | Additivity of the cluster operator and failure of truncated CI |
| H5 | Møller–Plesset theory | MP2 formula and sign, zero-temperature limit of C5 |
| H6 ★ | Kohn–Luttinger anomaly | Zero-temperature limit of finite-temperature perturbation theory with degeneracy |

## Draft statements

Notation. `M` spin orbitals, `Fock M` the Fock space of B1, `Φ_S` the determinant occupying the set `S` of orbitals,
`h` a one-body matrix and `V` an antisymmetrized two-body tensor with `H = Σ h_pq a†_p a_q + ¼ Σ V_pqrs a†_p a†_q a_s a_r`.

- **H1 · Slater–Condon.** For `|S| = |S'| = N`,
  1. `⟨Φ_S, H Φ_S⟩ = Σ_{i∈S} h_ii + ½ Σ_{i,j∈S} V_ijij`,
  2. if `S' = S \ {i} ∪ {a}` then `⟨Φ_{S'}, H Φ_S⟩ = ± (h_ai + Σ_{j∈S} V_ajij)`,
  3. if `S'` differs from `S` in two orbitals `i,j → a,b` then `⟨Φ_{S'}, H Φ_S⟩ = ± V_abij`,
  4. if `|S \ S'| ≥ 3` the matrix element vanishes.
  The sign is the permutation sign of the CAR ordering and must be stated explicitly. A two-body operator that is not
  antisymmetrized gets the direct-minus-exchange form.
- **H2 · Brillouin.** If the determinant built from the first `N` columns of a unitary `u` is a stationary point of the
  Hartree–Fock energy `hfEnergy` under unitary rotations, then `⟨Φ_i^a, H Φ⟩ = 0` for every occupied `i` and virtual
  `a` in the rotated basis. Equivalently the Fock matrix is block diagonal between occupied and virtual orbitals.
- **H3 · Exponential ansatz.** Fix a reference `Φ = Φ_S`. Let `𝔗` be the span of excitation operators
  `a†_{a₁}⋯a†_{a_k} a_{i_k}⋯a_{i₁}` with all `a` virtual and all `i` occupied, `k ≥ 1`. Then
  1. every `T ∈ 𝔗` is nilpotent and the `T`'s commute, so `e^T` is a finite sum,
  2. `T ↦ e^T Φ` is a bijection from `𝔗` onto `{Ψ ∈ N-particle sector | ⟨Φ, Ψ⟩ = 1}`,
  3. `Ψ = e^T Φ` is an eigenvector of `H` with eigenvalue `E` exactly when the projected equations
     `⟨Φ, e^{-T} H e^T Φ⟩ = E` and `⟨Φ_μ, e^{-T} H e^T Φ⟩ = 0` hold for every excited determinant `Φ_μ`. So untruncated
     coupled cluster is full CI.
- **H4 · Size consistency.** For two subsystems with orbitals `A ⊔ B`, no interaction between them, and references
  `Φ_A ∧ Φ_B`, the cluster operator of the product ground state is `T_A + T_B`. As a counterexample, CI truncated at
  doubles on two noninteracting copies of the two-site Hubbard model has energy strictly above twice the single-copy CID
  energy, for every `U > 0`. The exact constants come from the dimer and need checking numerically first.
- **H5 · Møller–Plesset.** With `H = F + λW`, `F` the Fock operator of a nondegenerate HF determinant, the second-order
  Rayleigh–Schrödinger energy is `E₂ = -¼ Σ_{ijab} |V_abij|² / (ε_a + ε_b - ε_i - ε_j) ≤ 0`. In addition, if the
  ground state of `H₀` is nondegenerate, the β → ∞ limit of the C5 coupling coefficients of `-β⁻¹ log Z(λ)` gives the
  Rayleigh–Schrödinger coefficients through second order.
- **H6 ★ · Kohn–Luttinger anomaly.** If the ground state of `H₀` is degenerate, the β → ∞ limit of the second-order
  coefficient of `-β⁻¹ log Z(λ)` can differ from the naive second-order Rayleigh–Schrödinger value. Kohn and Luttinger raised this issue in 1960. Hirata analyzed first-order splitting and the
  finite mismatch from second-order splitting, including the canonical free energy. H6 gives a machine-checked
  finite-dimensional formulation of the agreement criterion and explicit examples of both behaviors.
  [Hirata, Phys. Rev. A 103, 012223 (2021)](https://doi.org/10.1103/PhysRevA.103.012223)

## Order of work

H1 → H2 (uses HF stationarity) → H3 (nilpotent algebra, independent of H1) → H4 → H5 → H6. The [C5 quadratic coefficient](../../QM/Finite/MatsubaraCoupling.lean) already uses the ordered insertions for the partition trace. H5 takes the logarithm of that trace and evaluates its coefficient limits for a simple ground state.

## References

- J. C. Slater, Phys. Rev. 34, 1293 (1929). E. U. Condon, Phys. Rev. 36, 1121 (1930).
- J. Čížek, J. Chem. Phys. 45, 4256 (1966). T. Rohwedder and R. Schneider, ESAIM M2AN 47, 1553 (2013).
- W. Kohn and J. M. Luttinger, Phys. Rev. 118, 41 (1960), https://doi.org/10.1103/PhysRev.118.41.
- S. Hirata, Int. J. Quantum Chem. 121, e26700 (2021).
