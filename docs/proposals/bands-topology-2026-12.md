# Proposal: band theory, nearsightedness and topology (J1–J5)

**Status.** Proposed on 2026-12-04. Miguel approved J1 and J2 on 2026-12-05, and both are proved
([Bloch and k-points](../../QM/Finite/Bands/Bloch.lean), [nearsightedness](../../QM/Finite/Bands/Nearsightedness.lean)).
J1 uses the characters of any finite abelian group of cells, with the explicit k-grid on `(ℤ/L)ᵈ` as a corollary. In
J1 the Bloch matrix is `Σ_R e^{ik·R} H_{0R}` for Bloch waves `e^{ik·R}`. In J2 the spectral bound `‖H‖ ≤ K` is stated
for the eigenvalues, the distance is any function vanishing on the diagonal with the triangle inequality, and the proof
uses a polynomial approximation in place of Combes–Thomas. Miguel approved J3 on 2026-12-05. The [Lean proof](../../QM/Finite/Topology/LatticeChern.lean)
works on any finite abelian grid with two chosen steps. Miguel approved the frame-independence milestone of J4
on 2026-12-05. On a cyclic chain with nonzero neighboring overlaps, the full overlap product is gauge invariant,
so both frames give exactly the same principal phase. Miguel approved the Wannier-centre identity on the same
date, with centres defined modulo a unit cell from the eigenvalue phases of one complete circuit of the
projected position shift. The approved SSH theorem completes J4 on even grids with distinct positive hoppings
and nonzero neighboring overlaps. The two hopping regimes have lower-band phase zero and π modulo 2π.
[SSH chain](../../QM/Finite/Topology/SSH.lean)
[Discrete Berry phase](../../QM/Finite/Topology/DiscreteBerryPhase.lean) · [Wannier-centre proof](../../QM/Finite/Topology/WannierCentre.lean)

The repository has periodic continuum systems (unit tori) but no band theory. These items use finite periodic lattices
(tight binding with `m` orbitals per cell on `(ℤ/L)ᵈ`), which keeps everything finite-dimensional. Home folder
`QM/Finite/Bands` (new) for J1–J2 and `QM/Finite/Topology` (new) for J3–J4, namespace `QM.Finite`.

| ID | Topic | First Lean milestone |
|---|---|---|
| J1 | Bloch's theorem and k-point sampling | Block diagonalization and the supercell–k-grid equivalence |
| J2 | Nearsightedness | Size-independent exponential decay of the gapped density matrix |
| J3 | Lattice Chern number | Integrality of the Fukui–Hatsugai–Suzuki number on any k-grid |
| J4 | Modern theory of polarization | Gauge invariance of the discrete Berry phase and the Wannier centre |
| J5 | Continuum identification | Exact Chern number on all sufficiently fine square grids |

## Draft statements

- **J1 · Bloch and k-points.** Let `H` act on `ℂ^{(ℤ/L)ᵈ × Fin m}` and commute with lattice translations. Then the
  discrete Fourier transform is unitary and conjugates `H` to `⊕_{k ∈ (2π/L)(ℤ/L)ᵈ} h(k)`, with
  `h(k) = Σ_R e^{-ik·R} H_{0R}`. Consequently, for every function `f`,
  `L^{-d} tr f(H) = L^{-d} Σ_k tr f(h(k))`. So an `L^d`-cell supercell calculation at Γ equals the `L^d`-point
  Monkhorst–Pack-type grid calculation, which is the identity plane-wave codes rely on. The Γ-centred and shifted grids
  differ by a twist (boundary phase), which links to the flux results of F5.
- **J2 · Nearsightedness.** Let `H` be Hermitian on a finite graph with hopping range `r` (`H_xy = 0` when
  `dist(x,y) > r`), `‖H‖ ≤ K`, and no spectrum in `(μ - δ, μ + δ)`. Let `P = 1_{(-∞, μ)}(H)`. Then
  `|P_xy| ≤ C e^{-γ dist(x,y)}`, where `C` and `γ > 0` depend only on `K`, `δ` and `r`, not on the graph or its size.
  The proof follows Combes–Thomas. Conjugating by `e^{γ dist(x,·)}` changes `H - z` by at most
  `K(e^{γr} - 1)`, so the resolvent conjugated this way stays bounded on a contour around the occupied spectrum.
  Then the Riesz formula (`QM/Finite/Riesz.lean`) represents `P`. This underlies Kohn's nearsightedness principle and
  linear-scaling electronic structure.
- **J3 · Lattice Chern number.** On an `L₁ × L₂` grid of the Brillouin torus let `P(k)` be rank-`n` projectors with
  orthonormal frames `u(k)`. Define link variables `U_μ(k) = det(u(k)† u(k + e_μ))` and assume every
  `U_μ(k) ≠ 0`. Then the Fukui–Hatsugai–Suzuki number
  `c = (2πi)⁻¹ Σ_k Log(U₁(k) U₂(k+e₁) U₁(k+e₂)⁻¹ U₂(k)⁻¹)`, with the principal logarithm, is an integer that does not
  depend on the choice of frames. Integrality holds because each plaquette logarithm equals the signed sum of link
  logarithms plus `2πi n_p`, and the link terms cancel on the torus. Independence from the gauge follows the same way.
- **J4 · Polarization.** For a gapped one-dimensional chain with `L` cells, the discrete Berry phase
  `φ = -Im Log Π_k det(u(k)† u(k + 2π/L))` is independent of the frames modulo 2π. It equals `2π` times the sum of
  Wannier centres (positions of the eigenvectors of the projected position operator `P e^{2πiX/L} P`) modulo 2π. For the
  SSH chain the phase is `0` or `π` according to the winding number.

## Order of work

J1 → J2 (uses J1 only for examples) → J3 → J4. J2 is the most valuable single item.

## References

- W. Kohn, Phys. Rev. Lett. 76, 3168 (1996), https://doi.org/10.1103/PhysRevLett.76.3168.
- J. M. Combes and L. Thomas, Commun. Math. Phys. 34, 251 (1973).
- M. Benzi, P. Boito and N. Razouk, SIAM Rev. 55, 3 (2013).
- T. Fukui, Y. Hatsugai and H. Suzuki, J. Phys. Soc. Jpn. 74, 1674 (2005), https://doi.org/10.1143/JPSJ.74.1674.
- R. D. King-Smith and D. Vanderbilt, Phys. Rev. B 47, 1651 (1993), https://doi.org/10.1103/PhysRevB.47.1651.
- R. Resta, Rev. Mod. Phys. 66, 899 (1994).

## J5 · Continuum identification

Covered by the 2026-12-15 roadmap pre-approval. The [quantization theorem](../../QM/Finite/Topology/Chern/Grid.lean) starts with a periodic continuously differentiable rank-one orthogonal projector in any finite orbital dimension. This includes the occupied projector of a gapped two-band model when it has this regularity. Only a separate normalized frame at each point is required.

For every positive tolerance, the [plaquette phase error](../../QM/Finite/Topology/Chern/Plaquette.lean) is bounded by the tolerance times the area once the mesh is fine enough. Summing and using J3 proves integrality of the curvature integral in units of $2\pi$ and eventual exact equality on square grids. The threshold is existential.
