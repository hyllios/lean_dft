# Research roadmap

**Updated 2026-12-06.** This page lists what is open and what to do next. Main theorems are listed in
[MAIN_RESULTS](MAIN_RESULTS.md) and proved in the blueprint. Detailed plans live in [proposals](proposals/),
and the dated history is in the [formalization log](formalization-log.md).

| Track | 🟡 Partly proved | ⬜ Open |
|---|---|---|
| [B · Finite-mode many-body theory](#track-b) |  | B7 generalized Pauli theorem |
| [E · Continuum operator theory](#track-e) |  | E3 lower-bound follow-up, E5 stability of matter, E7 relativistic |
| [F · Research frontier](#track-f) | F1 semiclassical exchange, F2 limits, F4 Wilson’s argument |  |
| [G · Superconductivity](#track-g) | G4 adiabatic time scales | G5–G8 |
| [H · Wavefunction methods](#track-h) | H4 Fock-space CID follow-up | H5–H6 |
| [K · Exact lattice-model results](#track-k) | K3 Marshall sign rule | K1, K2, K4 |
| [L · Response and correlation energies](#track-l) | L3 Casida and Thouless |  |
| [M · Molecules and symmetry](#track-m) | M2 conical intersections, M3 Hellmann–Feynman | M4 |
| [N · Numerical analysis](#track-n) | N1 SCF convergence | N3 |

## Next

| # | Item | Next action |
|---|---|---|
| 1 | **F4 · Wilson reconstruction** | Prove strict positivity at each nucleus for the molecular ground states of E4. |
| 2 | **Statements to review** | Review the H4 Fock-space CID statement and the drafts for K1 and the Roothaan part of N1. |
| 3 | **F1 and E3** | Derive the screened exchange coefficient from the polarization integrals. Offer the proved Kato–Rellich results to Physlib. |

## Open work by track

<a id="track-b"></a>

### B. Finite-mode many-body theory

- **B7 ⬜ Generalized Pauli theorem.** Prove the Schubert criterion for pure spectra in the remaining range
  `3 ≤ N`, `2N ≤ d`, and `d ≥ 8`. Necessity requires the flag-variety pairing for divided differences and
  nonempty Schubert intersections. Sufficiency requires the relative moment-polytope theorem and its branching
  multiplicities. [Reductions and open inputs](proposals/pauli-constraints-2026-12.md)

<a id="track-e"></a>

### E. Continuum operator theory

- **E3 ⬜ Lower-bound follow-up.** Kato–Rellich part (iii), the abstract lower bound, is postponed until spectral calculus is
  available. Hardy’s inequality supplies the lower bounds in use.
- **E5 ⬜** Lieb–Thirring (Rumin's proof), Thomas–Fermi with Teller's theorem, and Lieb–Oxford. [Proposal](proposals/continuum-mean-field-2026-12.md)
- **E7 ⬜** Dirac–Coulomb self-adjointness and the order-1/c² Pauli reduction. [Proposal](proposals/continuum-mean-field-2026-12.md)

<a id="track-f"></a>

### F. Research frontier

Keep at least one research-scale problem active.

- **F1 🟡 Semiclassical exchange.** Derive the screened Yukawa exchange coefficient from the polarization
  integrals. Its weak-screening limit is already proved to be 7/81. [Weak-screening proof](../DFT/Continuum/HEG/ExchangeGradient/Yukawa.lean)
- **F2 🟡 Limits.** Prove the Hohenberg–Kohn, Kohn–Sham and thermodynamic limits. The fixed-mode kinetic energy
  and positive-temperature heat trace provide the starting point on the ring. [Fixed-mode limit](../QM/ManyBody/Torus/Ring/DiscreteKinetic.lean) · [Heat-trace limit](../QM/ManyBody/Torus/Ring/HeatTraceLimit.lean) · [Plan](proposals/periodic-2026-12.md)
- **F4 🟡 Wilson’s argument.** Extend reconstruction to molecular ground states by proving pointwise positivity
  of the density at each nucleus. The marginal theorem gives almost-everywhere positivity under a joint
  nonvanishing hypothesis. Real analyticity away from the nuclei is a later question.
  [Molecular ground states](../QM/Schrodinger/HVZ/FermionicBinding.lean) · [Marginal positivity](../QM/ManyBody/Marginal.lean) · [Wilson hypotheses](../DFT/Continuum/Coulomb/Wilson.lean)

<a id="track-g"></a>

### G. Superconductivity and electron–phonon theory

- **G4 🟡 Adiabatic time scales.** Extend the leakage estimate for a prescribed, uniformly gapped nuclear path
  to coupled Born–Oppenheimer dynamics. [Prescribed-path theorem](../QM/Finite/Adiabatic.lean)
- **G5–G8 ⬜** Migdal, Eliashberg, Mermin–Wagner and Kohn–Luttinger. [Plan](proposals/superconductivity-2026-12.md)

<a id="track-h"></a>

### H. Wavefunction methods

- **H4 🟡 CID follow-up.** Identify the reduced two-dimer CI matrices with the Fock-space CID problem.
  The energy inequality is proved for the matrices. The identification has numerical checks and awaits
  statement approval. [Reduced-matrix proof](../QM/ManyBody/Wavefunction/SizeConsistency.lean)
- **H5–H6 ⬜** MP2 (H5) and the Kohn–Luttinger anomaly at zero temperature (H6, research-scale).
  [Proposal](proposals/wavefunction-methods-2026-12.md)

<a id="track-k"></a>

### K. Exact results for lattice models

- **K3 🟡 Marshall sign rule.** Extend the spin-½ result to general spins and prove Lieb–Mattis ordering.
  [Spin-½ proof](../QM/ManyBody/Lattice/Marshall.lean)
- **K1, K2, K4 ⬜** Lieb's half-filled Hubbard theorem (K1), Nagaoka's theorem (K2), and the exact Hubbard dimer
  functional (K4). [Proposal](proposals/lattice-models-2026-12.md)

<a id="track-l"></a>

### L. Response theory and correlation energies

- **L3 🟡 Casida and Thouless.** Prove the Hartree–Fock second-variation result. The stable RPA and Casida
  eigenspaces are already identified at positive frequencies. [Eigenspace equivalence](../QM/ManyBody/Response/RingRiccati.lean)

<a id="track-m"></a>

### M. Molecules and symmetry

- **M2 🟡 Conical intersections.** Prove the higher-dimensional codimension theorem.
  [Real two-level case](../QM/Finite/ConicalIntersection.lean)
- **M3 🟡 Hellmann–Feynman.** Prove analytic perturbation at a simple level and extend the force formula
  to continuum molecules. [Finite-dimensional gapped case](../QM/Finite/HellmannFeynman.lean)
- **M4 ⬜** The virial theorem. [Proposal](proposals/molecules-2026-12.md)

<a id="track-n"></a>

### N. Numerical analysis of electronic structure

- **N1 🟡 SCF convergence.** Prove the Roothaan convergence or two-cycle alternative under a uniform gap. The optimal-damping
  result gives a first-order condition at accumulation points. [Optimal-damping proof](../QM/ManyBody/SCF/OptimalDamping.lean)
- **N3 ⬜** Basis-set convergence rates from the Kato cusp (research-scale). [Proposal](proposals/numerical-analysis-2026-12.md)

## How we work

- **Miguel:** writes or approves definitions and statements, and reviews the statement diffs before merging
  ([AGENTS §4](AGENTS.md)).
- **Agents:** prove, one folder each, registered in [LOCKS](LOCKS.md). Lean builds run in sequence on the shared host
  ([build notes](../README.md#building)).
- **Weekly:** refactor, deduplicate and upstream (`ForMathlib` → Mathlib, `QM` → PhyslibAlpha). **On each Physlib release:**
  bump and rerun all checks (AGENTS §6). **Monthly:** summary and a decision on papers.
- **Scope:** finite-dimensional results move fast with Mathlib. Continuum operator theory is built with Physlib rather
  than duplicated. Limit theorems connect the two.
- **Roadmap upkeep:** keep this page short. When an item is finished, add one line to the [log](formalization-log.md),
  remove it from this roadmap, and delete its proposal (it remains in git history).
