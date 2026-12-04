# Proposal: variational HVZ and existence of molecular ground states (2026-12-01)

**Status.** The full HVZ theorem, Zhislin binding, ground-state existence and the density cusp hold for both the unrestricted and spinless fermionic Hamiltonians. The unrestricted proof was completed on 2026-12-02 and the fermionic proof on 2026-12-04. Miguel approved H1–H7 and F1–F3 on 2026-12-01, including the use of PhyslibAlpha’s singular-sequence definition of the essential spectrum. [Blueprint](../../blueprint/src/chapters/hvz.tex) · [Fermionic HVZ](../../QM/Schrodinger/HVZ/FermionicUpper.lean) · [Fermionic binding](../../QM/Schrodinger/HVZ/FermionicBinding.lean)

The min–max statement approved on 2026-12-04 is proved for both sectors and every positive level index, including multiplicity and saturation at ionization. [Molecular min–max theorem](../../QM/Schrodinger/HVZ/MolecularMinMax.lean)

## 0. Goal and why not the full HVZ theorem

The goal is the first hypothesis of F4 Tier 2 (Wilson's argument for ground-state densities). The molecular Hamiltonian
with `N` electrons, `Σ_k Z_k > N - 1` and fixed nuclei has a ground state, an eigenfunction `ψ ∈ H²` with eigenvalue
`E_N = inf σ(H_N)`.

The full HVZ theorem says `σ_ess(H_N) = [E_{N-1}, ∞)`. Stating it needs the spectrum and the essential spectrum of an
unbounded self-adjoint operator, and proving the inclusion `⊇` needs Weyl sequences. The spectral theorem for unbounded
operators is in PhyslibAlpha but not in reviewed Physlib, and the repo does not import PhyslibAlpha (roadmap E1).

The ground state needs only one half of HVZ, `inf σ_ess ≥ E_{N-1}`, and it can be stated and proved with quadratic forms
alone. This is the **variational HVZ** route (Simon's geometric method, Zhislin's theorem). The full spectral statement
can be added later on top of it, once the spectral theorem is available.

## 1. Statements

Notation. `H_N` is the closure of the molecular Hamiltonian (atomic units), `q_N(ψ) = Re⟨ψ, H_N ψ⟩`. The symmetry class
`S` is either *no symmetry* or *fermionic* (antisymmetric under exchange of electron coordinates). See decision 2.

**H1 (variational energy).** `E_N^S = inf {q_N(ψ) : ψ ∈ 𝓢 ∩ S, ‖ψ‖ = 1}`. It is finite (`molecularHamiltonian_bddBelow`)
and equal to the same infimum over `D(H_N) ∩ S`. For `N = 0` it is `0`.
The [Schwartz-core equality](../../QM/Schrodinger/HVZ/SchwartzCore.lean) and its [fermionic counterpart](../../QM/Schrodinger/HVZ/FermionicEnergy.lean) hold for all `N`.

**H2 (IMS localisation).** If `J_a` are smooth with bounded derivatives and `Σ_a J_a² = 1`, then for Schwartz `ψ`,
`q_N(ψ) = Σ_a q_N(J_a ψ) - ½ Σ_a ‖ |∇J_a| ψ ‖²`.

**H3 (variational HVZ lower bound).** For every `ε > 0` there are `R` and a smooth `J_0` supported in
`{|x_j| ≤ 2R for all j}` with `0 ≤ J_0 ≤ 1` such that on the Schwartz core in the sector,
`q_N(ψ) ≥ q_N(J_0 ψ) + E_{N-1}^S ‖√(1 - J_0²) ψ‖² - ε ‖ψ‖²`.
The [approved H3 statement](../../blueprint/src/chapters/hvz.tex) charges the localization error to the full norm.
For a bound eigenstate of energy `E`, integration by parts gives
`q_N(J_0 ψ) = E ‖J_0 ψ‖² + ½ ∫ |∇J_0|² |ψ|²`. Charging the error only to the exterior mass would
contradict this identity whenever that mass is positive and `ε < E_{N-1}^S - E`.

Proof idea. Partition `1 - J_0² = Σ_i J_i²` with `J_i` supported where electron `i` is farther than `R` from every
nucleus. On the support of `J_i` the attraction of electron `i` is at most `Σ_k Z_k / (R/2)`, its repulsion is
nonnegative and its kinetic energy is nonnegative, so `H_N ≥ H_{N-1}` (the other electrons) up to `ε`. Apply H1 for
`N - 1` fiberwise in `x_i`. The IMS error is `O(1/R²)`. Only `E_{N-1}` appears, so no monotonicity in `N` is needed.

**H4 (local compactness, Rellich–Kondrachov).** A sequence bounded in `H¹(ℝⁿ)` and supported in a fixed ball has an
`L²`-convergent subsequence. Mathlib lacks this. Proof by Fourier transform. High frequencies are uniformly small by the
`H¹` bound. The low-frequency parts `û_n` are uniformly bounded and uniformly Lipschitz because the supports are bounded,
so Arzelà–Ascoli (in Mathlib) gives uniform convergence on the frequency ball.

**Implementation note (2026-12-01).** H4 is proved in a weakly-null form for `H²`-bounded sequences,
`ψ_n ⇀ 0 ⇒ ‖1_B ψ_n‖ → 0`. The proof writes `ψ = G_λ ⋆ (-½Δ + λ)ψ` with the integrable Bessel kernel and uses that
convolution with an `L¹` kernel followed by a cut-off maps weakly null sequences to norm-null ones. This needs neither
Fourier analysis on `L²` nor Arzelà–Ascoli. It is all that F1 needs. H5 is then derived from F1 instead of from a
minimising sequence. Approximate eigenvectors at `E_N` exist by an elementary resolvent argument, and a weak limit of
them is nonzero because `E_N < E_{N-1} ≤ inf σ_ess`, so it is a ground state. This avoids lower semicontinuity of the
Coulomb form. The `H¹` subsequence form of H4 is not needed and is not proved.

**H5 (existence of a ground state).** If `E_N^S < E_{N-1}^S`, there is `ψ ∈ D(H_N) ∩ S`, `‖ψ‖ = 1`, with
`H_N ψ = E_N^S ψ`.

Proof idea. Take a minimising sequence. H3 with `ε < E_{N-1} - E_N` keeps a fixed fraction of the mass inside the ball,
and H4 extracts a convergent subsequence of `J_0 ψ_n`. Weak lower semicontinuity of the form (via the closed form or
directly from `H¹` weak limits plus Hardy for the potential) gives a minimiser. A minimiser satisfies
`⟨H_N φ, ψ⟩ = E_N ⟨φ, ψ⟩` for every Schwartz `φ`, so `ψ ∈ D(H_N^*) = D(H_N)` by essential self-adjointness.

**H6 (Zhislin's binding inequality).** If `Σ_k Z_k > N - 1` then `E_N^S < E_{N-1}^S`.

Proof idea. Trial function `Φ_{N-1} ⊗ f_L` with `Φ_{N-1}` a near-minimiser for `N - 1` electrons (Schwartz, nearly
supported in a ball) and `f_L` a fixed profile dilated to scale `L` and translated far away. The far electron sees net
charge `Σ Z_k - (N - 1) > 0` at distance `~L`, gaining `-c/L`, while its kinetic energy is `O(1/L²)`. In the fermionic
case the trial function is antisymmetrised, and the exchange terms are `o(1/L)` because the supports separate.

**H7 (ground states of molecules).** H5 and H6 together say that every molecule with `Σ_k Z_k > N - 1` has a ground state in
`H²`. With K6 its density has Steiner's cusp, is continuous, is differentiable off the nuclei and integrates to `N`.

## 1b. The full HVZ theorem (approved 2026-12-01)

PhyslibAlpha defines the essential spectrum of a self-adjoint operator by singular (Weyl) sequences,
`PhyslibAlpha.ProbabilisticTheory.QuantumMechanics.Essential.essSpectrum`. Here `λ ∈ σ_ess(A)` when there are
`ψ_n ∈ D(A)` with `‖ψ_n‖ → 1`, `ψ_n ⇀ 0` weakly and `‖(A - λ)ψ_n‖ → 0`. The file needs only reviewed Physlib
(`IsSelfAdjoint` for `LinearPMap`) and builds with our toolchain in seconds. It does not need the spectral theorem.
For self-adjoint operators this is the usual essential spectrum (Weyl's criterion).

Notation as in §1, no symmetry, `N ≥ 1`, `H_N` self-adjoint (closure of the essentially self-adjoint Hamiltonian).

**F1 (HVZ, lower inclusion).** `σ_ess(H_N) ⊆ [E_{N-1}, ∞)`.

Proof idea. Let `ψ_n` be a singular sequence for `λ`. Then `q_N(ψ_n) → λ` and the kinetic energy of `ψ_n` is bounded
(Hardy). On Schwartz approximants H3 gives `q_N(ψ_n) ≥ q_N(J_0 ψ_n) + E_{N-1}‖√(1 - J_0²) ψ_n‖² - ε ‖ψ_n‖²`. By H4, `J_0 ψ_n → 0` in `L²` because
`ψ_n ⇀ 0`, so `q_N(J_0 ψ_n) ≥ E_N ‖J_0 ψ_n‖² → 0` and `‖√(1 - J_0²) ψ_n‖ → 1`. Hence `λ ≥ E_{N-1} - ε` for every `ε`.

**F2 (HVZ, upper inclusion).** `[E_{N-1}, ∞) ⊆ σ_ess(H_N)`.

Proof idea, by induction on `N`. There are Schwartz `φ_m` (functions of `N - 1` electrons) with `‖φ_m‖ = 1` and
`‖(H_{N-1} - E_{N-1}) φ_m‖ → 0`. If `E_{N-1} < E_{N-2}` this comes from the ground state (H5) and the Schwartz core.
Otherwise `E_{N-1} = E_{N-2} ∈ σ_ess(H_{N-1})` by F2 for `N - 1`. For `N - 1 = 0`, `φ` is the constant `1`. Multiply by
a wave packet of electron `N` with momentum `√(2(λ - E_{N-1}))`, spread over scale `L` and translated to distance `L²`.
The cross terms (attraction to the nuclei, repulsion from the other electrons) are `O(1/L)` on the packet, and the
packets are weakly null as `L → ∞`.

**F3 (HVZ).** `σ_ess(H_N) = [E_{N-1}, ∞)`.

Extra infrastructure. F2 needs the identification of `ℝ^{3N}` with `ℝ^{3(N-1)} × ℝ³` that takes the `N`-electron
Hamiltonian to `H_{N-1} ⊗ 1 + 1 ⊗ (-½Δ - Σ_k Z_k/|x_N - R_k|) + Σ_j 1/|x_j - x_N|`. `embedPos` and
`measurePreserving_embedPos` do most of it, with `OtherSpace N` identified with `Space ((N - 1) * 3)`.

The fermionic version of F1–F3 needs the restriction of `H_N` to the antisymmetric subspace as a self-adjoint operator
on that subspace. It comes after the no-symmetry version.

**Dependency (2026-12-01).** Weak sequential compactness reuses
`InnerProductSpace.exists_subseq_inner_tendsto_of_norm_le` (`ForMathlib/Analysis/InnerProductSpace/WeakHilbertLimit.lean`),
whose statement Miguel approved on 2026-12-01.

## 2. Decisions for Miguel

1. **Variational HVZ instead of the full HVZ theorem** (§0). Recommended now, full HVZ later on top of it.
2. **Symmetry.** No symmetry first, then fermionic. The no-symmetry case is the honest physical ground state only for
   distinguishable particles. Wilson's argument needs the fermionic ground state. H3 and H5 are the same for both, while H6
   needs the antisymmetrised trial function in the fermionic case. Spin can be included by `2^N` components later, or by
   restricting to a fixed spin sector.
3. **H4 location.** `ForMathlib/Analysis/Sobolev/Rellich.lean`, stated for `H¹` functions given as Schwartz limits or
   for the repo's `SobolevSubmodule`. It is a Mathlib candidate.

## 3. Positivity of `ρ(R_k)`, not part of this proposal

For the no-symmetry ground state, `ψ > 0` (Perron–Frobenius for a positivity-improving semigroup) and hence
`ρ(R_k) > 0`. That needs the heat semigroup and is not small. For the fermionic ground state, positivity of `ρ` at the
nuclei is not covered by Perron–Frobenius. Whether it is known in general must be checked in the literature before it is
proposed.

## 4. Order and effort

H1 (small) → H2 (small–medium) → H4 (medium, independent) → H3 (medium–large) → H5 (medium) → H6 (medium, fermionic
large). H4 can run in parallel with H1–H3.

## 5. Risks

- **Fiberwise application of H1 in H3.** Needs Schwartz fibers and Fubini for the quadratic form. The tools exist
  (`embedPos`, `measurePreserving_embedPos`).
- **Lower semicontinuity in H5.** The Coulomb part is not weakly continuous on `H¹` in general, but it is compact
  relative to the kinetic energy on bounded regions. With H4 this is standard but must be written.
- **Fermionic exchange terms in H6.** Bookkeeping over `N!` permutations, standard but long.
