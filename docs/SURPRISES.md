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
  `DFT.ft_theorem2_counterexample`, `DFT.square_not_mem_omega` (blueprint `thm:ft_theorem2_counterexample`).
- **Hohenberg–Kohn fails on a connected lattice.** On the square, `(3/4, −3/4, −3/4, 3/4)` and
  `(5/4, −1/4, −5/4, 1/4)` share a ground state (two spinless fermions). HK holds only generically
  (Lebesgue-a.e. potential). `DFT.hk_fails_square`, `DFT.generic_hk_lattice_fermions`.
- **Convergence of MYKSODA (Penz et al., PRL 123, 037401 (2019)) is overstated.** `‖x_{i+1} − x_i‖ → 0`
  does not give a Cauchy sequence (erratum with P. E. Lammert). What is true and formalized: energies decrease,
  accumulation points exist and are regularized ground-state quasi-densities, energies converge to the
  minimum, KS potentials converge along a subsequence. `KohnSham/Iteration`, `KohnSham/RegularizedKS`.

## Densities and representability

- **Pure-state v-representability fails on open sets of densities** (lattice, 2026-11-29). Densities of degenerate
  ground ensembles fill regions of full dimension, and pure states reach only part of each. How much degeneracy is needed
  depends on the field: our `latticeScope` uses real states, and then two fermions on the triangle already fail
  (`ρ = (2/3, 2/3, 2/3)` needs weights 1/3 on all three configurations, and no sign choice is orthogonal to the excited
  state `(1, −1, 1)`); complex `H₀` fails at two-fold degeneracy (4 sites, 1 particle); real `H₀` with complex states
  needs three-fold degeneracy. Known in the literature (Penz–van Leeuwen 2021, 2023; Levy 1982, Lieb 1983 had vague
  arguments), but the original roadmap conjecture F3 had it the other way round. ROADMAP §6.6.
- **An N-representable density that is not v-representable, for every N.** On a line,
  `ρ ∝ (1 − 2|x − ½|)²` (a squared tent, with a kink) is N-representable but not (ensemble) v-representable
  for continuous `v` and any continuous symmetric interaction, bosons or fermions. Ground-state densities
  are C¹. `DFT.Continuum.Line.kink_nrep_not_vrep` (blueprint `thm:line_kink`).
- **Positivity of fermionic Neumann ground-state densities needs no non-degeneracy.** Unique continuation
  alone suffices. `gsNH_ne_zero_fer`, `gsNH_ne_zero`.
- **For Neumann walls, cosine completeness was not needed** for the H¹ approximation; a weak form suffices.

## Hypotheses that turned out unnecessary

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

## Hypotheses that turned out necessary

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

## Conventions and open points

- **Conventions leak.** With `γ_ij = ⟨c_i† c_j⟩`, the one-body matrix of a Slater state is `v̄ diag(n) vᵀ`:
  natural orbitals are complex conjugates of the "obvious" ones and γ is the transpose of the usual ρ(x, x′).
- **Half-integer orbital angular momentum is not excluded by the algebra.** We prove every integer `l` and
  `|m| ≤ l` occurs in L²(ℝ³), but excluding half-integers needs completeness of the spherical harmonics
  (stage D of A4++); the textbook "single-valuedness" argument is not a proof.
- **Hartree–Fock energy** is defined with `Re(…)`; it matches the usual definition only for Hermitian
  `h` and `V`.
