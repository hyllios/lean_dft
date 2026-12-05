# Which Green's functions are physical?

## Appendix B. Lean correspondence

The paper studies the retarded one-body Green's function G of a finite, number-conserving fermionic
system. Here h is the one-body Hamiltonian, V the fixed interaction, γ the one-body reduced
density matrix and Σ the self-energy. The result labels follow the [paper plan](../proposals/green-paper-plan-2026-11.md).
All declarations in the tables are in the `QM.Green` namespace. The source links open the defining
modules. The numbered theorem labels refer to the December draft.

All nine numbered theorems now have Lean proofs. Lean also verifies positivity of the
ensemble second-moment correction, uniqueness of the dimer singlet at nonzero hopping,
and nonrepresentability of the witness in Eq. (9). Appendix B records these as hand-checked.
The thermal-atom calculation, additional worked examples in Sec. IV.D, approximate dimer
weights in Sec. VI.A, and numerical benchmarks remain separately checked in the paper.

## Representability and moment conditions

| Paper statement | Lean declaration | Source file |
|---|---|---|
| O3. On one mode every N- or V-representable Green’s function is free. | `isNRepGreen_one_mode`, `isVRepGreen_one_mode` | [OneMode.lean](../../QM/Green/OneMode.lean) |
| S1–S2. In the upper half-plane an ensemble Green’s function is invertible and −Im Σ is positive semidefinite. | `isUnit_greenEns`, `posSemidef_neg_imPart_selfEnergy_ens` | [SelfEnergy.lean](../../QM/Green/SelfEnergy.lean) |
| N1–N2. Hole and particle weights sum to γᵀ and 1 − γᵀ. The adjacent particle-number sectors bound the number of poles of an eigenstate Green’s function. | `sum_hole_weight`, `sum_particle_weight`, `greenMat_eq_sector` | [Representability.lean](../../QM/Green/Representability.lean) |
| S3. The high-frequency limit of the eigenstate self-energy is the Hartree–Fock self-energy. | `tendsto_selfEnergy` | [HighFrequency.lean](../../QM/Green/HighFrequency.lean) |
| D.1–D.2. The second-moment correction Σ₂ is positive semidefinite and is determined by the interaction and the one- and two-body density matrices. | `posSemidef_sigma2`, `posSemidef_sigma2_ens`, `sigma2_eq_kV` | [SecondMoment.lean](../../QM/Green/SecondMoment.lean) |
| R5.1–R5.2. A two-mode G is one-particle N-representable exactly when it has a Lehmann representation with a common pole-pair sum and complementary weights in one orthonormal basis. A four-pole example satisfies the weight and pole-count bounds but admits no such representation. | `isNRepGreen_two_mode_one_iff`, `quarterG_lehmann_not_isNRepGreen` | [TwoMode/Complete.lean](../../QM/Green/TwoMode/Complete.lean) |
| Eq. (9). The four Pauli residues violate the common-eigenbasis condition for one particle on two modes. | `commute_two_mode_green`, `not_isNRepGreen_pauliWitness` | [PauliWitness.lean](../../QM/Green/TwoMode/PauliWitness.lean) |
| A.4. In the vacuum and fully occupied sectors the N-representable Green’s functions are exactly the free ones. | `isNRepGreen_zero_iff`, `isNRepGreen_full_iff` | [Vacuum.lean](../../QM/Green/Vacuum.lean) |
| T3. For a Hubbard atom with degenerate one-body levels and nonzero U, the ensemble self-energy equals its static Hartree–Fock value exactly when γ is a projector. | `selfEnergy_hubH_eps`, `selfEnergy_hubH_eps_static_iff` | [TwoMode/Spectrum.lean](../../QM/Green/TwoMode/Spectrum.lean) |
| R3.1–R3.2. A pure one-particle state on two modes has a static self-energy. An ensemble has at most four poles. | `selfEnergy_static_of_pure`, `isNRepGreen_two_mode_four_poles` | [TwoMode/Ensemble.lean](../../QM/Green/TwoMode/Ensemble.lean) |

## Recovering the one-body Hamiltonian

| Paper statement | Lean declaration | Source file |
|---|---|---|
| B.1–B.2. The first moment and γ recover h at fixed V for eigenstate ensembles. | `eq_of_hasFirstMoment`, `eq_of_greenEns_eq` | [FixedInteraction.lean](../../QM/Green/FixedInteraction.lean) |
| B.3. On two modes with nonzero U, an excited state and a ground state can have equal G and different h. | `hubH_green_not_injective` | [TwoMode/FixedU.lean](../../QM/Green/TwoMode/FixedU.lean) |
| C.1. With chemical-potential gaps in both ensembles, equal G implies equal γ and, at fixed V, equal h. | `rdm1Ens_eq_of_activeGap`, `eq_of_greenEns_eq_of_activeGap` | [FixedInteraction.lean](../../QM/Green/FixedInteraction.lean) |
| Theorem 5. For a fixed repulsive pair interaction, selected one-particle ground states of two distinct Hermitian Hamiltonians have different densities and the same Green function, given by Eq. (13). | `selectedGround_not_injective` | [SelectedGround.lean](../../QM/Green/GroundEdge/SelectedGround.lean) |
| Theorem 6. With a fixed interaction positive on antisymmetric pairs, the equal-weight ensemble of the whole ground space determines h for one particle or one hole, including at a coincident addition and removal pole. | `IsVRepGreenEqBy.unique_one`, `IsVRepGreenEqBy.unique_one_hole` | [One particle](../../QM/Green/GroundEdge/OneParticle.lean), [one hole](../../QM/Green/GroundEdge/OneHole.lean) |
| Theorem 8. The spectral trial energy is the target expectation and attains its minimum on the domain with a gap between active transitions. | `trialEnergy_eq_expectation_of_activeGap`, `isLeast_trialEnergy_of_activeGap` | [TrialEnergy.lean](../../QM/Green/TrialEnergy.lean) |
| T2. At fixed U ≥ 0, the Green’s function determines h among nondegenerate one-particle ground states on two modes. | `hubH_green_injective` | [TwoMode/Spectrum.lean](../../QM/Green/TwoMode/Spectrum.lean) |
| U.1–U.3. For pole-separated ensembles, classifying hole poles gives finitely many candidate h. Nested hole sets or a unique subset with the required residue trace give uniqueness. | `eq_of_pole_separated`, `mem_candidates`, `eq_of_pole_separated_nested`, `eq_of_pole_separated_unique` | [Uniqueness.lean](../../QM/Green/Uniqueness.lean) |
| U.5. For a strictly unique ground state, the HK inequality gives uniqueness if the interaction pair form on the density-matrix difference has nonpositive real part. | `hk_green`, `eq_of_hk_green` | [Uniqueness.lean](../../QM/Green/Uniqueness.lean) |
| U.6. For the two-mode Hubbard atom with U ≥ 0, a strictly unique ground state determines h against all ground-state ensemble competitors. | `hubbard_green_determines_h_all` | [TwoMode/FixedU.lean](../../QM/Green/TwoMode/FixedU.lean) |
| U.7. For on-site Hubbard interactions, equal G constrains each occupation through the diagonal of Σ₂. | `sigma2_onsite_diag`, `density_of_greenMat_eq_onsite` | [HubbardSigma2.lean](../../QM/Green/HubbardSigma2.lean) |

## Thermal and local Green’s functions

| Paper statement | Lean declaration | Source file |
|---|---|---|
| Thermal round trip. A normalized finite Lehmann spectrum is representable iff its reconstructed Hamiltonian is Hermitian on Fock space and its exact Gibbs Green’s function reproduces the input in the upper half-plane. | `thermal_round_trip` | [ThermalStability.lean](../../QM/Green/ThermalStability.lean) |
| Thermal stability. At fixed V, β and μ, the integrated difference of cumulative residues controls the errors in γ and h, including for different pole sets. | `thermal_density_on_grid`, `thermal_inverse_stability` | [ThermalStability.lean](../../QM/Green/ThermalStability.lean) |
| B4.2, B4.8. The Gibbs density matrix yields the Gibbs-weighted Lehmann ensemble Green’s function. | `gibbs_eq_sum_gibbsWeight`, `greenState_gibbs` | [GibbsState.lean](../../QM/Green/GibbsState.lean) |
| B4.3. The grand-canonical and canonical Green’s functions converge to their equal-weight minimizing ensembles as β → ∞. | `tendsto_greenEns_gibbsWeight`, `tendsto_greenEns_canonWeight` | [GibbsState.lean](../../QM/Green/GibbsState.lean) |
| Fluctuation–dissipation. Fermi-weighted Lehmann residues recover the thermal one-body density matrix. | `rdm1Ens_transpose_eq_fermi` | [Thermal.lean](../../QM/Green/Thermal.lean) |
| B4.9–B4.10. At fixed β and μ, thermal G determines γ. At fixed V it also determines h and the self-energy on the thermal representable set. | `rdm1Ens_eq_of_gibbs`, `eq_of_greenEns_eq_of_gibbs`, `exists_isThermalVRepBy`, `IsThermalVRepBy.unique`, `selfEnergy_eq_of_isThermalVRepBy` | [Thermal.lean](../../QM/Green/Thermal.lean) |
| L.1–L.3. At fixed density–density interaction, local G determines the on-site energies at fixed β and μ, or at zero temperature with gaps. Fixed hopping then determines h. | `rdm1Ens_diag_eq_of_gibbs`, `eq_of_greenEns_diag_eq_of_gibbs`, `diag_eq_of_greenEns_diag_eq_of_activeGap` | [LocalGreen.lean](../../QM/Green/LocalGreen.lean) |

## Dyson branches and Hubbard benchmarks

| Paper statement | Lean declaration | Source file |
|---|---|---|
| R1. At half filling the Hubbard-atom skeleton relation has two roots. The spurious root is causal, fails the high-frequency limit and gives a nonfree bare propagator. The principal branch switches roots on the imaginary axis. | `skeleton_relation`, `skeleton_roots`, `posDef_neg_imPart_spurious`, `not_tendsto_spurious`, `spurious_G0_not_free`, `closedForm_of_le`, `closedForm_of_lt` | [TwoMode/Branches.lean](../../QM/Green/TwoMode/Branches.lean) |
| A.1, A.3′. One-particle ground-state representability at fixed U on two modes, including the pure two-pole criterion, exclusion of three distinct poles and the degenerate-level case. | `isVRepGreen_hubbard_iff`, `isVRepGreen_pure_iff`, `not_isVRepGreen_of_three_poles`, `isVRepGreen_deg_iff` | [TwoMode/FixedU.lean](../../QM/Green/TwoMode/FixedU.lean) |
| T4. At fixed U ≥ 0 the one-particle Dyson equation has a unique solution among equal-weight ground-state representable Green’s functions on two modes. | `hubbard_dyson_unique` | [TwoMode/Basic.lean](../../QM/Green/TwoMode/Basic.lean) |
| R4. At nonzero hopping the half-filled Hubbard dimer has a unique singlet ground state up to phase, an explicit Green’s function, self-energy and charge gap. Its ground-state Green’s function determines h under the gap hypotheses. | `Dimer.ground_hubbardDimer_unique`, `Dimer.greenMat_hubbardDimer`, `Dimer.selfEnergy_hubbardDimer`, `Dimer.selfEnergy_hubbardDimer_not_static`, `Dimer.isChemGap_hubbardDimer`, `Dimer.hubbardDimer_green_determines_h` | [HubbardDimer.lean](../../QM/Green/HubbardDimer.lean) |

## Even bosonic quartic moments (R6)

For the real-line weight proportional to
$\exp(-a x^2/2-gx^4/4)$ with $a,g>0$, set $u_k=\langle x^{2k}\rangle$.
Integrating the derivative of $x^{2k+1}\exp(-a x^2/2-gx^4/4)$ gives
$g u_{k+2}+a u_{k+1}=(2k+1)u_k$. With $u_0=1$, every moment is affine in
$s=u_1$. Each condition $u_k\geq0$ therefore bounds $s$. At $a=g=1$, intersecting
these bounds through $k=256$ puts $s$ between 0.4679199165 and 0.4679199175
(rounded outwards). Independent integration gives 0.467919916974.

Testing $\langle p(x)^2\rangle\geq0$ gives shorter certificates for two nearby
candidate branches. Both evaluations below use the recurrence in exact arithmetic.

| Candidate $s$ | Polynomial $p(x)$ | $\langle p^2\rangle$ at $a=g=1$ |
|---|---|---|
| 0.467 | $x^7-10x^5+23x^3-11x$ | $16248s-7595=-898/125$ |
| 0.469 | $x^6-5x^4+5x^2-1$ | $495-1056s=-33/125$ |

Run `python3 numerics/green/quartic_moments.py` to reproduce the bounds, witnesses
and three quadrature comparisons. For every $a,g>0$, Lean proves that the normalized
real-line moments satisfy the recurrence and give its unique nonnegative solution.
Two distinct candidates would bound every partial sum of the harmonic series.
The fermionic integral remains open. [Lean proof](../../QM/Green/QuarticMoments.lean) ·
[Exact certificates](../../numerics/green/quartic_moments.py) · [Blueprint proof](../../blueprint/src/chapters/qm_green.tex)
