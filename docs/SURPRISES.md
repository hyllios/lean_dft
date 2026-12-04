# Surprises from the formalization

Results, hypotheses and corrections that came out of the Lean proofs and were not obvious beforehand:
counterexamples to published claims, assumptions that turned out to be unnecessary (or necessary),
and statements that were false as first written. Newest first within each section. Each entry names the
Lean declaration or blueprint label so it can be checked.

Kept up to date during the work: add an entry whenever a proof forces a hypothesis
into the open, drops one, or refutes a draft statement.

## Published claims that are wrong or incomplete

- **Theorem 2 of Farzanehpour–Tokatly (lattice TDDFT) is false.** Two spinless fermions on a square,
  ground state of `v = (3/4, −3/4, −3/4, 3/4)`: the density `n(t) = ρ₀ + (t−t₀)²/2 (q(ψ₀) − w)` with
  `w = (1, 1, −1, −1)` is consistent (smooth, conserves particles, right initial density and current), yet no
  potential produces it. The published proof assumes that `ŵψ₀ = λψ₀` forces `w` constant; that holds only if
  `ψ₀` has no zero amplitudes, and the zeros of `ψ₀` are exactly where Hohenberg–Kohn fails.
  `DFT.Lattice.TDDFT.ft_theorem2_counterexample`, `DFT.Lattice.TDDFT.square_not_mem_omega` (blueprint `thm:ft_theorem2_counterexample`).
- **Hohenberg–Kohn fails on a connected lattice.** On the square, `(3/4, −3/4, −3/4, 3/4)` and
  `(5/4, −1/4, −5/4, 1/4)` share a ground state (two spinless fermions). HK holds only generically
  (Lebesgue-a.e. potential). `DFT.Lattice.HK.hk_fails_square`, `DFT.Lattice.GenericHK.generic_hk_lattice_fermions`.
- **Convergence of MYKSODA (Penz et al., PRL 123, 037401 (2019)) is overstated.** `‖x_{i+1} − x_i‖ → 0`
  does not give a Cauchy sequence (erratum with P. E. Lammert). What is true and formalized: energies decrease,
  accumulation points exist and are regularized ground-state quasi-densities, energies converge to the
  minimum, KS potentials converge along a subsequence. `KohnSham/Iteration`, `KohnSham/RegularizedKS`.

## Green's functions and self-energies

- **Five exact Matsubara samples rule out a three-pole fit to the one-particle Hubbard atom** (2026-12-04).
  Choose either diagonal entry of the ground-state ensemble Green's function and any five distinct positive
  fermionic Matsubara frequencies. Every fit with three distinct real poles and strictly positive weights
  misses at least one sample. The exact entry has at most two poles. Clearing denominators in the difference
  gives a polynomial of degree at most four, so agreement at five points would force identical residues,
  including a zero residue at the extra pole. `QM.Green.exists_fermionFreq_diagonal_ne_three_pole_fit`.
- **The thermal inverse map is Lipschitz, and its constant grows with `β`** (2026-12-04). At fixed `V`, `β` and `μ`,
  compare two finite Lehmann spectra on the union of their pole sets (the poles may differ) by the integrated
  discrepancy of their cumulative residues. Then the density matrices differ by at most `β D / 4` and the one-body
  Hamiltonians by at most `(1 + β C_V / 4) D`. The bound degrades as `β → ∞`, which matches the zero-temperature
  picture, where a charge gap is needed. The same moments give an exact round-trip test: they select the only possible
  `h`, so computing the Gibbs `G` of that one Hamiltonian decides representability for all `h`.
  `QM.Green.thermal_inverse_stability`, `QM.Green.thermal_round_trip`.
- **For the zero-dimensional quartic model, positivity alone fixes the moments.** The integration-by-parts recurrence
  `g u_{k+2} + a u_{k+1} = (2k+1) u_k` with `u_0 = 1` leaves `u_1` free. Nonnegativity at every order (no Hankel or
  determinacy condition) already selects one solution, through a harmonic-series growth argument, and that solution
  is the sequence of normalized moments of `exp(-a x²/2 - g x⁴/4)`.
  `QM.Green.quarticMoments_unique`, `QM.Green.quarticMoments_iff_eq_integral`.

- **The Herglotz property does not select the physical branch of `Σ[G]`; representability does.** For the
  Hubbard atom with `n = ½` the skeleton relation `Σ_c² + Σ_c G⁻¹ = (U/2)²` has the physical root `(U/2)²/w`
  and the spurious root `-w` (`w = z - ε - U/2`, Kozik–Ferrero–Georges at `T = 0`). The spurious self-energy is
  Herglotz, but it has no high-frequency limit and its `G₀` is not a free Green's function. The two roots
  coincide at the branch point `w² = -(U/2)²` (the first draft said they always differ).
  `QM.Green.neg_imPart_spurious`, `not_tendsto_spurious`, `spurious_G0_not_free`, `skeleton_roots_eq_iff`.
- **Pure two-mode states have static self-energies.** For one particle on two modes and any Hermitian
  number-conserving `H`, `Σ(z) = G₀⁻¹ - G⁻¹` is independent of `z`; any approximation with a dynamical
  self-energy (GW included) gives a non-representable `G` for a pure state. Ensembles have at most four poles.
  `QM.Green.selfEnergy_static_of_pure`, `not_isNRepGreenPure_of_dynamic`, `isNRepGreen_two_mode_four_poles`.
  Numerically (`numerics/green/gw_hubbard_atom.py`) self-consistent GW for the half-filled atom converges to a
  Herglotz `G` with about five poles (exact: two), its undamped iteration oscillates above `U β ≈ 20`, and it
  has a further, non-Herglotz fixed point: the one-point-model phenomena, in a representable model.
- **N-representability does not repair conserving approximations; the interaction-dependent second moment
  separates them.** For the half-filled Hubbard atom, self-consistent GW, second Born and T-matrix all converge
  to Herglotz, metallic Green's functions with 4–5 poles (exact: 2); projecting onto the representable set at
  each step lands next to the same wrong solution. The exact second-order coefficient of the self-energy,
  `Σ₂ = U² n(1-n)`, is met by GW and second Born (within ~4%) but missed by the T-matrix (~40%).
  `QM.Green.tendsto_selfEnergy_second`, `tendsto_selfEnergy_hubH_eps_second`, `numerics/green/gw_hubbard_atom.py`.
- **The Herglotz and sum-rule conditions are not sufficient for N-representability, even for two modes.**
  `¼ Σ_{x ∈ {0,1,2,10}} (z - x)⁻¹ · 1` has four poles with positive semidefinite weights adding up to `1` but is
  not the Green's function of any two-mode one-particle ensemble. The complete condition pairs the poles
  (`a₁ + b₁ = a₂ + b₂ = E₁₂ - E_∅`) and makes the weights rank-one projectors of one orthonormal basis.
  `QM.Green.isNRepGreen_two_mode_one_iff`, `quarterG_lehmann_not_isNRepGreen`.
- **"HK for G" needs `U ≥ 0`.** For the Hubbard atom, `h ↦ G` is injective on non-degenerate `h` only for
  `U ≥ 0`: for `U < 0` and `e₂ + U = e₁` the two poles merge and `G = (z - e₁)⁻¹` for every eigenvector.
  `QM.Green.hubH_green_injective`, `hubbard_dyson_unique`.
  The real condition is a charge gap, not the sign of `U`: for any number of modes and any fixed `V`, eigenstate
  ensembles with `E_{N+1}^0 + E_{N-1}^0 > 2 E_N^0` have `γᵀ` = the total weight below the gap, and then
  `h = M₁[G] - Σ_HF[γ]` (`eq_of_greenEns_eq_of_gap`). The `U < 0` counterexample is exactly a zero gap. Outside
  ground states the retarded `G` alone is not enough even for `U > 0` (`hubH_green_not_injective`).
- **Repulsion does not guarantee the charge gap that C.1 needs.** The 4-site Hubbard ring with `U = 2`, `N = 3` has
  `E_4 + E_2 - 2E_3 = -0.037` (pair binding). Adding `ε Σ_{i<j} n_i n_j` shifts this by exactly `ε`, so even a strictly
  repulsive interaction (`ε = 0.01`) can leave particle and hole poles interleaved. For generic random repulsive `V` on
  `M ≤ 6` modes the gap stayed above the lowest pair eigenvalue of `V`. `numerics/green/green_fixed_w_gap.py`.
- **Representability tests separate approximations that agree on Herglotz.** On the asymmetric Hubbard dimer,
  one-shot 2B, GW and T-matrix are all Herglotz, with four poles and an exact particle-number cut. But all three
  fail the inversion `h = M₁ - Σ_HF[γ]` (B.1), because the `γ` under their poles is not the `γ` of their static
  part. GW and T-matrix also fail `diag Σ₂ = U² n(1-n)` (D) even when symmetric. `numerics/green/green_hubbard_dimer.py`.
- **Self-consistency buys representability, not accuracy.** On the Hubbard dimer, self-consistent 2B, GW and
  T-matrix satisfy the inversion `h = M₁ - Σ_HF[γ]` (B.1) exactly, and their one-shot versions violate it when
  the dimer is asymmetric. Yet one-shot 2B on Hartree–Fock is exact for the symmetric dimer, and self-consistency
  moves 2B and GW away from the exact `G` (and over-polarizes the density). `numerics/green/green_dimer_selfconsistent.py`.
- **Beyond the gap, `G` pins down `h` only through fragile coincidences.** For pole-separated ensembles,
  `γᵀ` is the sum of residues over the hole poles, so `h` is unique when only one set of poles has residue
  trace `N` (`eq_of_pole_separated_unique`). On the non-convex Hubbard ring this holds, but with a margin of
  ~1e-8: many poles carry residues of trace 1e-8–1e-3, so other pole sets come within 1e-6 of `N`.
  `numerics/green/green_uniqueness.py`.
- **The second moment repairs what the residue traces cannot.** For on-site interactions without partner
  coherence, `diag Σ₂ = U² n(1-n)` involves only densities (`sigma2_onsite_diag`). On the non-convex ring, all
  10–17 alternative hole sets per sample that match the trace `N` within 1e-6 violate it, while the true set
  satisfies it to 1e-15. And on two modes with `U ≥ 0` a Hohenberg–Kohn inequality for `G` excludes even
  competitors with mixed poles (`hubbard_green_determines_h_all`).

## Densities and representability

- **The η-pair state has pair long-range order even though every anomalous pair expectation vanishes** (2026-12-04).
  Removing a pair changes the particle number, so `⟨cᵢcⱼ⟩ = 0` in the fixed-number state. The two-particle
  reduced density matrix measures the coherence of moving a pair between sites. For `m` pairs on `L > 0` sites,
  its normalized staggered mode has eigenvalue `2m(L−m+1)/L`. The factor of two comes from counting both
  orderings of each pair. At half pair filling on an even lattice, the eigenvalue is exactly `L/2 + 1`.
  `QM.ManyBody.etaPairState_anomalous_eq_zero`, `QM.ManyBody.rdm2_etaPairState_mulVec`.
- **A minimizing ensemble can skip a particle-number sector** (2026-12-04). At fixed mean particle number,
  two sectors suffice to attain the lower convex envelope of a finite table of sector ground energies.
  For `(E₀, E₁, E₂) = (0, 1, 0)`, an equal mixture of the empty and two-particle sectors has mean number one
  and energy zero. A state confined to the one-particle sector costs one. Interpolation between adjacent
  sectors gives the ensemble energy when the line through their energies supports the whole table from below.
  `DFT.Lattice.KohnSham.exists_two_sector_minimizer`, `DFT.Lattice.KohnSham.numberEnsembleEnergy_adjacent`.
- **The cuboctahedron gives an ensemble-only uniform density** (2026-12-04). For two spinless fermions on the
  12-site cuboctahedron, `ρ = 1/6` on every site is ensemble v-representable but not pure-state v-representable. The
  same holds on a whole neighbourhood inside the zero-potential degeneracy region. It is a concrete, symmetric instance
  of the open-set failure below. `DFT.Lattice.Degeneracy.Cuboctahedron.uniform_exclusion`.
- **Two-fermion natural occupations pair up even when they are degenerate.** For any pure two-fermion state, the
  number of natural occupations at or above any positive threshold is even. The statement allows degenerate occupations
  and zero modes, which is what the flag (Schubert-type) tests of the Klyachko programme need for `N = 2`.
  `QM.ManyBody.Klyachko.even_card_occupation_superlevel`.
- **Borland–Dennis comes with a quantitative quasipinning bound.** For three fermions in six orbitals with strictly
  ordered natural occupations, the weight outside the three pinned determinants is at most
  `(λ₅ + λ₆ − λ₄)/(λ₃ − λ₄)`: the Borland–Dennis deficit divided by the middle gap. Saturation forces pinning exactly.
  `QM.ManyBody.Klyachko.borlandDennis_quasipinning`, `QM.ManyBody.Klyachko.borlandDennis_pinning`.

- **Pure-state v-representability fails on open sets of densities** (lattice, 2026-11-29). Densities of degenerate
  ground ensembles fill regions of full dimension, and pure states reach only part of each. How much degeneracy is needed
  depends on the field: our `latticeScope` uses real states, and then two fermions on the triangle already fail
  (`ρ = (2/3, 2/3, 2/3)` needs weights 1/3 on all three configurations, and no sign choice is orthogonal to the excited
  state `(1, −1, 1)`); complex `H₀` fails at two-fold degeneracy (4 sites, 1 particle); real `H₀` with complex states
  needs three-fold degeneracy. Known in the literature (Penz–van Leeuwen 2021, 2023; Levy 1982, Lieb 1983 had vague
  arguments), but the original roadmap conjecture F3 had it the other way round. blueprint chapter `unified` (F3).
- **An N-representable density that is not v-representable, for every N.** On a line,
  `ρ ∝ (1 − 2|x − ½|)²` (a squared tent, with a kink) is N-representable but not (ensemble) v-representable
  for continuous `v` and any continuous symmetric interaction, bosons or fermions. Ground-state densities
  are C¹. `DFT.Continuum.Line.GroundState.kink_nrep_not_vrep` (blueprint `thm:line_kink`).
- **Positivity of fermionic Neumann ground-state densities needs no non-degeneracy.** Unique continuation
  alone suffices. `gsNH_ne_zero_fer`, `gsNH_ne_zero`.
- **For Neumann walls, cosine completeness was not needed** for the H¹ approximation; a weak form suffices.

## Hypotheses that turned out unnecessary

- **Steiner's density cusp needs no decay hypothesis** (2026-12). Every `H²` eigenfunction of the molecular Hamiltonian
  (distinct nuclei, atomic units) has a continuous representative whose density is finite, continuous,
  differentiable off the nuclei, and satisfies `ρ̄_{R_k}'(0⁺) = −2 Z_k ρ(R_k)`. The textbook proofs assume exponential
  decay; a local estimate is enough. `QuantumMechanics.SpaceDQuantumSystem.steiner_cusp`,
  `QuantumMechanics.SpaceDQuantumSystem.steiner_density` (blueprint `thm:steiner-cusp`).
- **Kato regularity and HVZ needed neither Calderón–Zygmund nor Rellich–Kondrachov** (2026-12). Local compactness
  in the kinetic domain comes from writing `ψ = G_λ ⋆ (T + λ)ψ` with the Bessel kernel `G_λ ∈ L¹`. The ground state
  comes from approximate eigenvectors at the bottom of the form: their weak limit is nonzero, since otherwise `E_{n+1}`
  would lie in the essential spectrum. No lower semicontinuity of the energy is needed.
  `QuantumMechanics.SpaceDQuantumSystem.tendsto_eLpNorm_indicator_of_weaklyNull_molecular`,
  `QM.Schrodinger.HVZ.exists_ground_state`, `QM.Schrodinger.HVZ.molecule_ground_state`.

- **The Gibbs variational principle does not need the strict Klein inequality.** Uniqueness of the minimizer
  is usually derived from `D(ρ‖σ) = 0 ⇒ ρ = σ`, which Physlib does not have. In an eigenbasis `ψ_i` of `ρ`, the
  classical Gibbs inequality and the Peierls–Jensen inequality `e^{-β⟨ψ,Kψ⟩} ≤ ⟨ψ, e^{-βK} ψ⟩` both have elementary
  equality cases (Boltzmann weights; `ψ` an eigenvector, by strict convexity), and together they force `ρ = ρ_β`.
  The strict Klein inequality for Gibbs states then follows instead of being needed. `QM.Finite.freeEnergy_eq_iff`,
  `QM.Finite.qRelativeEnt_gibbsState_eq_zero_iff` (blueprint `thm:gibbs-variational`).
- **Wick's theorem for quasi-free states holds for every Hermitian γ**, not only `0 ≤ γ ≤ 1`. The identity
  `tr(ρ_γ c†⋯c† c⋯c) = det γ` is pure algebra; the bounds only make `ρ_γ` a state.
- **Lieb's variational principle does not need h Hermitian.** The only input is that the interaction is
  positive semidefinite on pairs, and only on the antisymmetric pair space. The kinetic term adds a linear
  function and plays no role. `lieb_variational`. Attractive interactions (Hubbard `U < 0`) genuinely break it.
- **Generic HK with weighted hopping:** only one lemma (`Lval_ne_zero`) uses a sign condition on the edge
  amplitudes (`∃ s, s·t_ab > 0` on every edge). `generic_hk_lattice_fermions_w`.
- **Unique continuation needs only interior weak derivatives on a compact set.** `LogData` (UCP) was first
  stated with weak derivatives against test functions on all of ℝᴺ, which forced a wall cutoff (`zetaA`) for
  Neumann states. With `P` compact and an internal C¹ cutoff, interior derivatives suffice, and the Neumann
  cutoff code disappeared (2026-11-28, `LogData.cpt`, `IsWDT.mul_cutoff`).
- **The mixed-density identity extends from continuous weights without compact support** (line, pair
  density): the old `int_rhoHat2_L1`/`int_rhoE2_L1N` proofs passed through compactly supported weights, but
  continuity alone suffices, and the L¹ extension needs no sign condition on the bound B
  (`integral_mul_eq_of_forall_C01`, 2026-11-28).
- **`isWDN_tens` does not need continuous factors** (tensor products of H¹ functions on [0,1]); the hypothesis
  was dropped when the Dirichlet and Neumann versions were merged into `isWDT_tens` (2026-11-28).

- **Sturm oscillation for Jacobi matrices barely needs symmetry or signs** (A7 Tier 1, 2026-11-29). Simple
  spectrum, uniqueness of eigenvectors, nonzero end entries and strict interlacing need only nonzero
  off-diagonal entries; real eigenvalues need only `J_{i,i+1}·J_{i+1,i} > 0`, not symmetry. The negative sign
  enters in exactly two places: opposite signs around an interior zero, and the count of k sign changes for the
  k-th eigenvector (all-positive off-diagonals give `n−1−k`; mixed signs give no clean count).
  `Matrix.IsJacobi.signVariations_eigenvector`.

- **The Sturm–Liouville oscillation theorem needs much less than expected** (A7 Tier 2, 2026-11-29). Continuity
  of `W` enters only through boundedness; no lift of the argument of `y' + i y` is needed (the Prüfer angle is
  defined by its own globally Lipschitz ODE); no limits `E → ±∞` are needed (two explicit comparisons suffice); and
  interlacing holds for any two eigenpairs with `E < E'` and any two zeros of `y`, not only consecutive eigenvalues
  and consecutive zeros. The delicate step is strict monotonicity of `θ(1; E)`: where both angles sit at a multiple
  of π their derivatives agree, so the naive fence argument fails. `SturmLiouville.exists_eigenvalues_oscillation`,
  `SturmLiouville.zeros_interlace`.

- **The chemical-potential gap of C.1 is a zero-temperature artifact** (2026-11-29). At any `β` (any sign) and
  `μ`, detailed balance assigns each pole of the thermal `G` its hole fraction `f(ω)`, so `γᵀ = Σ_ω f(ω) Res_ω G`
  and the thermal `G` determines `h` at fixed `V` with no gap, no unique ground state and no sign of `U`
  (`eq_of_greenEns_eq_of_gibbs`). The `U < 0` non-injectivity of T2/B.3 disappears at `T > 0`. The B4.9 step
  (`G` determines `γ`) does not even need the two Hamiltonians to share `V`.

## Hypotheses that turned out necessary

- **Wilson's argument needs ground states, not just eigenfunctions.** The cusp holds for every eigenfunction, but the
  positivity `ρ(R_k) > 0` that turns it into `Z_k = −ρ̄'(0⁺)/(2ρ(R_k))` does not: a one-electron 2p state of hydrogen has
  `ρ(R) = 0`, and the cusp then reads `0 = 0`. So F4 Tier 2 has to go through molecular ground states.
  `DFT.Continuum.Coulomb.IsCoulombicDensity` (the hypothesis), `QM.Schrodinger.HVZ.molecule_ground_state_density`.
- **The Borland–Dennis quasipinning bound needs `λ₃ > λ₄`.** At `λ₃ = λ₄` the natural orbitals, and with them the
  three "pinned" determinants, are not unique, and the weight outside them depends on the choice of basis.
  `QM.ManyBody.Klyachko.borlandDennis_quasipinning` (hypothesis `StrictAnti n`).

- **The |·| chain rule does not follow from the abstract test-class axioms.** A class of test functions closed
  under C¹ multiplication and relabelling, containing all C¹ functions supported in the open cube, is enough
  for linearity, uniqueness, product rule and restriction lemmas, but the chain rule for `|Φ|` needs a
  wall-specific approximating sequence (sine truncations for Dirichlet, cosine for Neumann). It becomes a
  property `TestFam.HasChain`, proved for each wall type (2026-11-28, in progress).
- **The bound dim H_l ≤ 2l+1 uses characteristic 0** (a step divides by `(c+2)(c+1)`).
- **`exists_hf_minimizer` needs N ≤ M** (otherwise there is nothing to minimize over).

## Statements false as first drafted

- **The cut-state contradiction (`false_of_split`) needs Ψ ≠ 0.** As first drafted it had no such
  hypothesis, and Ψ = 0 satisfies all the others. Fixed with `0 < ∫ Ψ²` (2026-11-28).
- **Removal poles need not lie below addition poles** in the Green's function: that would be convexity of
  `E(N)`, false in general (ROADMAP C7 trap).
- **"Excited-state `G` is not V-representable" (A.3, 2026-11-29) is false.** For the Hubbard atom with one
  particle, the `G` of the excited state of `h` is the ground-state `G` of another `h'` once the two poles swap
  roles (B.3). The correct statement is `|a - b| ≥ U` (`isVRepGreen_pure_iff`); similarly a degenerate-level `G`
  fixes only `|U|` (`isVRepGreen_deg_iff`), and R5 mixtures fail to be V-representable only when they have three or
  more distinct poles (`not_isVRepGreen_of_three_poles`).

## Conventions and open points

- **Conventions leak.** With `γ_ij = ⟨c_i† c_j⟩`, the one-body matrix of a Slater state is `v̄ diag(n) vᵀ`:
  natural orbitals are complex conjugates of the "obvious" ones and γ is the transpose of the usual ρ(x, x′).
- **Half-integer orbital angular momentum is not excluded by the algebra.** We prove every integer `l` and
  `|m| ≤ l` occurs in L²(ℝ³), but excluding half-integers needs completeness of the spherical harmonics
  (stage D of A4++); the textbook "single-valuedness" argument is not a proof.
- **Hartree–Fock energy** is defined with `Re(…)`; it matches the usual definition only for Hermitian
  `h` and `V`.
- **A namespace move can silently change elaboration** (2026-12-04 reorganization). After the torus lemma `MemH12.sub`
  moved away from the namespace of `MemH12`, dot notation `h.sub` resolved to `Summable.sub` and the proof timed out
  instead of failing with a clear error. A move must carry every dot-notation lemma along with its type.
