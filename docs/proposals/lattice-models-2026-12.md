# Proposal: exact results for lattice models (K1–K4)

**Status.** Proposed on 2026-12-04. The approved K3 spin-½ Marshall sign and sector uniqueness milestone is proved for positive exchange on every edge. The general-spin and total-spin claims remain drafts, as do K2 and K4. [Lean proof](../../QM/ManyBody/Lattice/Marshall.lean)
K1 milestones 1, 2 and 3a (the model, Lieb's attractive theorem, the partial particle–hole transformation) are
proved in lean_dft#5 ([Hubbard](../../QM/ManyBody/Lattice/Hubbard.lean) · [LiebAttractive](../../QM/ManyBody/Lattice/LiebAttractive.lean) · [HubbardParticleHole](../../QM/ManyBody/Lattice/HubbardParticleHole.lean); statements pending approval); the full K1 statement below is the next
issue ([SPEC §7](../../SPEC.md)). The draft K1 statement was **false** as written (site-dependent `U` in the `n↑n↓` form) and is corrected below.

Rigorous theorems about Hubbard and Heisenberg models provide benchmarks for lattice DFT and a research-scale flagship
(K1). Everything is finite-dimensional. Home folder `QM/ManyBody/Lattice` (new), namespace `QM.ManyBody`. The Hubbard
dimer item K4 belongs in `DFT/Lattice`. G7 (Mermin–Wagner) could move here later because it uses the same models.

| ID | Topic | First Lean milestone |
|---|---|---|
| K1 ★ | Lieb's theorem (1989) | Ground-state spin `\|\|A\| - \|B\|\|/2` for the half-filled bipartite Hubbard model |
| K2 | Nagaoka's theorem | Saturated ferromagnetism at `U = ∞` with one hole |
| K3 | Marshall sign rule and lattice Lieb–Mattis | Sign structure, uniqueness and level ordering for bipartite Heisenberg antiferromagnets |
| K4 | Exact functional of the Hubbard dimer | Closed-form `F[ρ]` and `v_xc[ρ]` |

## Draft statements

Notation. A finite connected graph `Λ = A ⊔ B` (bipartite when stated), real hoppings `t_xy` supported on edges, and the
Hubbard Hamiltonian `H = Σ_{xy,σ} t_xy c†_{xσ} c_{yσ} + Σ_x U_x n_{x↑} n_{x↓}`.

- **K1 ★ · Lieb's theorem.** Let `Λ` be bipartite and connected, `t` nonzero exactly on the edges, `U_x > 0` for all
  `x`, and `N = |Λ|`. Then the ground states of the particle–hole symmetric Hamiltonian
  `Σ t c†c + Σ_x U_x (n_{x↑} - ½)(n_{x↓} - ½)` in the `N`-particle sector have total spin `S = ½||A| - |B||` and form
  exactly one spin multiplet (dimension `2S + 1`). For constant `U` the same holds for `H` above (Lieb's statement).
  *Correction (2026-12-08):* with site-dependent `U` the `n↑n↓` form fails, e.g. on the 4-cycle with
  `U = (1, 1, 20, 20)` the ground state is a triplet below the singlet (SPEC D1); the two forms differ by the site
  potential `-½ Σ U_x n_x`. `|Λ|` even is not needed (SPEC D2). The proof uses spin-space reflection positivity:
  write states in the sector `N↑ = N↓` as matrices `W` with `ψ = Σ W_{αβ} |α↑⟩|β↓⟩`, show the energy does not increase
  under `W ↦ |W|` for attractive `U`, conclude with a Perron–Frobenius-type argument (Lieb's attractive theorem), and
  map the repulsive half-filled model to the attractive one by a partial particle–hole transformation. SPEC §7 gives
  a route to the spin value without Lieb's `U → ∞` limit. The Perron–Frobenius pieces in
  `DFT/Lattice/Basic/SingleParticle.lean` cannot be imported from `QM` (layering); reuse ideas only.
- **K2 · Nagaoka.** Let `U_x = ∞` (projected Hamiltonian on states with no doubly occupied site), `N = |Λ| - 1`, and
  `t_xy ≥ 0` in the sign convention above. Then a fully polarized state `S = N/2` is a ground state. If in addition
  `Λ` satisfies Tasaki's connectivity condition (every pair of neighboring spin configurations is linked by hole
  hopping around loops), the ground states form exactly one multiplet with `S = N/2`. The proof applies
  Perron–Frobenius in the configuration basis, where all off-diagonal elements are `≤ 0`.
- **K3 · Marshall and Lieb–Mattis.** For the Heisenberg model `H = Σ J_xy S_x·S_y` with strictly positive `J_xy` on the edges of a connected
  bipartite graph and spins `s`, the ground state in each `S^z` sector is unique. Its coefficients in the Ising basis
  have the sign `(-1)^{Σ_{x∈A}(s - m_x)}` up to an overall phase, where `m_x` is the `S^z` eigenvalue at `x`. The lowest energy `E(S)` with total spin `S`
  is nondecreasing for `S ≥ s||A| - |B||`, and the ground state has `S = s||A| - |B||`. The continuum line counterpart
  `DFT/Continuum/Line/GroundState/Applications/LiebMattisW.lean` is a different theorem (orbital Lieb–Mattis). Only the
  ideas carry over.
- **K4 · Hubbard dimer functional.** For two sites, two electrons, hopping `t > 0`, on-site `U ≥ 0` and site-potential
  difference `Δv`, the ground state is unique for every `Δv`. The density difference `Δn ∈ (-2, 2)` is a strictly
  monotone function of `Δv` with an explicit inverse. The Levy–Lieb functional `F(Δn)` is the minimum over a
  one-parameter family, equal to the expression of Carrascal et al. (written as a root of a cubic). This gives an exact
  `E_xc(Δn)`, `v_xc(Δn)` and a closed-form check of D1's adiabatic connection. It also gives explicit
  test values for the [lattice correlation-energy sign constraints](../../DFT/Lattice/KohnSham/AdiabaticConnection.lean).

## Order of work

K4 (warm-up and benchmark) → K3 → K2 → K1. K1 is the research-scale item that keeps the F-track rule of one active
hard problem.

## References

- E. H. Lieb, Phys. Rev. Lett. 62, 1201 (1989), https://doi.org/10.1103/PhysRevLett.62.1201.
- Y. Nagaoka, Phys. Rev. 147, 392 (1966). H. Tasaki, Prog. Theor. Phys. 99, 489 (1998).
- W. Marshall, Proc. R. Soc. A 232, 48 (1955). E. H. Lieb and D. Mattis, J. Math. Phys. 3, 749 (1962).
- D. J. Carrascal, J. Ferrer, J. C. Smith and K. Burke, J. Phys. Condens. Matter 27, 393001 (2015),
  https://doi.org/10.1088/0953-8984/27/39/393001.
- H. Tasaki, *Physics and Mathematics of Quantum Many-Body Systems*, Springer (2020).
