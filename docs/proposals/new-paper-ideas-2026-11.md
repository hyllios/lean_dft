# New paper ideas beyond the roadmap (2026-11-30)

Brainstorm after finishing the G-representability work (C7). Idea 1 has a proved finite-pole benchmark,
the [five-sample Hubbard-atom test](../../QM/Green/TwoMode/MatsubaraFit.lean). The electron–phonon models in
[G5 and G6](superconductivity-2026-12.md) could also be used to test the representability question in idea 7.
Each idea still needs a novelty search before it becomes a proposal. Miguel's shortlist is open. Claude's picks were 4, 3 and 8.

## Using G-representability outside many-body theory

1. **Analytic continuation with representability constraints.** Nevanlinna/MaxEnt continuation of Matsubara data
   enforces only Herglotz. Our necessary conditions (M₁ = h + Σ_HF[γ], Σ₂ ⪰ 0 as a function of (V, γ, Γ), hole weights
   summing to γᵀ, pole pairing) are convex/semidefinite and can be added to the continuation problem. Claim to test:
   they remove spurious continuations that are Herglotz. Theorem (which constraints are convex) + benchmarks.
   Audience: QMC/DMFT.
2. **Green's functions from quantum computers.** Measured G(t) are noisy and need not be representable. Analogue of
   purifying measured 2-RDMs onto the N-representable set; the thermal uniqueness theorem gives a stability statement
   (projection onto the V-representable set recovers h).
3. **Learning the Hamiltonian from spectroscopy.** Drop the fixed-V assumption: does G determine both h and V? The Σ₂
   identity is linear in V once γ and Γ are known, so a route exists to "the thermal G determines (h, V) for generic V".
   Hamiltonian learning for interacting fermions from spectroscopic data.

## New representability questions

4. **Computational complexity of G-representability.** 2-RDM N-representability is QMA-complete (Liu–Christandl–
   Verstraete); the universal DFT functional is QMA-hard (Schuch–Verstraete). How hard is deciding whether G is N- or
   V-representable? Easy for two modes (our characterization); expected QMA-hard in general. Short, high-impact.
5. **Two-time Green's functions out of equilibrium (Kadanoff–Baym).** Which G(t, t′) come from unitary evolution of a
   state? Target: GKBA propagation leaves the representable set at second order; exact counterexamples on the dimer.
   Possible partner: Stefano Pittalis.
6. **Zeros of G and Luttinger's theorem in finite systems.** Which zero structures of G are representable? A rigorous
   finite-Fock-space Luttinger theorem: when does the pole-minus-zero count equal N? Fails for the Hubbard atom at
   T = 0; find out exactly why. Bears on topology defined from zeros of G.
7. **Electron–boson self-energies.** Holstein / Migdal–Eliashberg: which electron–phonon self-energies are physical;
   does the Migdal approximation leave the representable set at strong coupling? Finite boson cutoff keeps it
   finite-dimensional and Lean-friendly.

## DFT

8. **Temperature as a selection principle for v-representability.** At T > 0 on a lattice the Gibbs variational
   principle is strict, so every interior density should be v-representable with a unique potential, with no
   genericity assumption. Main question: as T → 0, where pure-state v-representability fails, which ground-state
   ensemble does the limit select? Turns the negative v-rep results into a constructive one. Ingredients: B4, `DFT/Scope`.
9. **Ensemble DFT for excited states (Gross–Oliveira–Kohn).** Rigorous weight-dependent HK and v-representability on
   lattices; ensemble-weight analogues of our lattice HK failures. Current debates: density-driven correlations, ghost
   interactions. Pittalis works in this area.
10. **Lattice current-DFT with Peierls phases.** Does (ρ, j) determine (v, A) on a lattice? Expected: generically yes,
    with explicit exceptions (like generic lattice HK). Gauge machinery from D7.

## Smaller

11. **Pole-count rigidity.** Bound the number of poles of G and Σ for a pure state on M modes (M = 2: Σ static).
    Cheap test: too many poles rules an approximation out.
12. **Conditioning of the self-consistent Dyson map.** Even inside the representable set the map may be ill-conditioned;
    its condition number could explain convergence to the wrong branch from nearby starting points.
