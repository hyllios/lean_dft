# SPEC — lean_dft#1: the Matsubara formalism in finite dimensions (roadmap C4)

Issue #1 was opened without a description. Spec chose the next open item of `docs/ROADMAP.md`
that needs no human input: **C4, Matsubara formalism (KMS ⇒ (anti)periodicity, Matsubara sums as
residues)**, item 2 in the [roadmap priorities](docs/ROADMAP.md#2-priorities). It builds on the KMS condition (`QM/Finite/KMS`, B4.4) and
connects to the retarded Green's function of a Gibbs density matrix (`QM/Green/GibbsState`, C1).

`docs/AGENTS.md` §4 asks for human approval of statements. For this arena work item the statements
below are the specification written by the Spec role and reviewed with this merge request; the
Builder proves them as written and does not change them (use `arena spec-ask` if one looks wrong).

This file fixes the definitions and theorem statements. Conventions are in
[`CONVENTIONS.md`](CONVENTIONS.md), literature in [`REFERENCES.md`](REFERENCES.md). The statements
were checked numerically: a random 4×4 Hermitian `K` (periodicity, Lehmann form for fermionic and
bosonic frequencies, tail, both Matsubara sums) and an interacting 3-mode Fock-space Hamiltonian
(the continuation theorem M8, both sides from their definitions by quadrature, differences below
`1e-15`). All statements were type-checked against a mock of the two modules built on main
`8364202` (Lean 4.36.0, Mathlib through Physlib v4.36.0).

## 1. Deliverables and layering

| Module | Namespace | Imports (minimum) | Content |
|---|---|---|---|
| `QM/Finite/Matsubara.lean` | `QM.Finite` | `QM.Finite.KMS`, Mathlib's cotangent series | §2–§5 (M1–M7) |
| `QM/Green/Matsubara.lean` | `QM.Green` | `QM.Finite.Matsubara`, `QM.Green.GibbsState` | §6 (M8) |

- `QM/Finite` must not import `QM/ManyBody` or `QM/Green` (`scripts/ci/check_layers.py`).
- A pure-mathematics helper (e.g. the symmetric partial sums of `π cot πx`) may go to `ForMathlib`
  under its Mathlib namespace (for example `ForMathlib/Analysis/SpecialFunctions/Trigonometric/…`,
  namespace `Complex`); the names in §5 must still exist in namespace `QM.Finite`.
- Register every new module in `QM.lean` (and `ForMathlib.lean`). `lake build` only builds modules
  reachable from these roots; the acceptance tests import `QM.Finite.Matsubara` and
  `QM.Green.Matsubara` and fail if the oleans are missing.
- Regenerate `docs/MODULES.md` with `python3 scripts/ci/gen_module_index.py`.
- Each file: copyright header, module docstring `/-! # Title … ## Main results -/`, no `sorry`,
  `axiom`, `native_decide`, `implemented_by`, `unsafe`; `maxHeartbeats` only with a
  `-- heartbeats: <reason>` comment (`scripts/ci/check_hygiene.py --strict`).
- Write `memory/<path>.md` for every new or edited file.

## 2. Definitions (copy verbatim)

The acceptance tests check these by `rfl`. Write them as plain `noncomputable def`s with exactly
these bodies (no `irreducible_def`, no pattern matching), in namespace `QM.Finite`, with
`variable {d : Type*} [Fintype d] [DecidableEq d]` as in `QM/Finite/KMS.lean`.

```lean
/-- Imaginary-time Heisenberg picture `A(τ) = e^{τK} A e^{-τK}`: `heisC` at `t = -iτ`. -/
noncomputable def heisIm (K : Matrix d d ℂ) (τ : ℝ) (A : Matrix d d ℂ) : Matrix d d ℂ :=
  heisC K (-(I * τ)) A

/-- Matsubara (imaginary-time-ordered) Green's function with statistics factor `ζ`:
`G(τ) = -⟨A(τ) B⟩` for `τ ≥ 0` and `G(τ) = -ζ ⟨B A(τ)⟩` for `τ < 0`, `⟨X⟩ = Tr(ρ_β X)`. -/
noncomputable def matsubaraGreen (K : Matrix d d ℂ) (β : ℝ) (ζ : ℂ) (A B : Matrix d d ℂ) (τ : ℝ) :
    ℂ :=
  if 0 ≤ τ then -trace (gibbs K β * heisIm K τ A * B)
  else -(ζ * trace (gibbs K β * B * heisIm K τ A))

/-- Matsubara transform `G(iω) = ∫_0^β e^{iωτ} G(τ) dτ`. -/
noncomputable def matsubaraTransform (K : Matrix d d ℂ) (β : ℝ) (ζ : ℂ) (A B : Matrix d d ℂ)
    (ω : ℝ) : ℂ :=
  ∫ τ in (0 : ℝ)..β, Complex.exp (I * ω * τ) * matsubaraGreen K β ζ A B τ

/-- Fermionic Matsubara frequencies `ω_n = (2n + 1)π/β`. -/
noncomputable def fermionFreq (β : ℝ) (n : ℤ) : ℝ := (2 * n + 1) * Real.pi / β

/-- Bosonic Matsubara frequencies `ν_n = 2nπ/β`. -/
noncomputable def bosonFreq (β : ℝ) (n : ℤ) : ℝ := 2 * n * Real.pi / β
```

(`open Matrix Complex` is assumed, so `I = Complex.I` and `trace = Matrix.trace`.)

`ζ : ℂ` is arbitrary in every definition and in M2, M4, M5: the physical cases are `ζ = -1`
(fermionic operators, e.g. `A = c_i`, `B = c_j†`) and `ζ = +1` (bosonic operators). Nothing below
requires `ζ = ±1`; M4 and M5 only use `e^{iωβ} = ζ`.

## 3. Imaginary time, (anti)periodicity, frequencies (M1–M3)

In namespace `QM.Finite`, `{K : Matrix d d ℂ}` implicit where it is not explicit below.

```lean
-- M1
theorem heisIm_eq_exp (K : Matrix d d ℂ) (τ : ℝ) (A : Matrix d d ℂ) :
    heisIm K τ A = NormedSpace.exp ((τ : ℂ) • K) * A * NormedSpace.exp ((-(τ : ℂ)) • K)
theorem heisIm_zero (K A : Matrix d d ℂ) : heisIm K 0 A = A
theorem heisIm_add (K : Matrix d d ℂ) (τ σ : ℝ) (A : Matrix d d ℂ) :
    heisIm K (τ + σ) A = heisIm K τ (heisIm K σ A)

-- M2 (KMS ⇒ (anti)periodicity; jump at τ = 0)
theorem matsubaraGreen_sub_beta (hK : K.IsHermitian) (β : ℝ) (ζ : ℂ) (A B : Matrix d d ℂ)
    {τ : ℝ} (h0 : 0 < τ) (hβ : τ < β) :
    matsubaraGreen K β ζ A B (τ - β) = ζ * matsubaraGreen K β ζ A B τ
theorem tendsto_matsubaraGreen_nhdsLT_zero (hK : K.IsHermitian) (β : ℝ) (ζ : ℂ)
    (A B : Matrix d d ℂ) :
    Tendsto (matsubaraGreen K β ζ A B) (𝓝[<] 0) (𝓝 (-(ζ * trace (gibbs K β * (B * A)))))

-- M3
theorem cexp_fermionFreq {β : ℝ} (hβ : β ≠ 0) (n : ℤ) :
    Complex.exp (I * fermionFreq β n * β) = -1
theorem cexp_bosonFreq {β : ℝ} (hβ : β ≠ 0) (n : ℤ) :
    Complex.exp (I * bosonFreq β n * β) = 1
```

Mathematics. `heisIm K τ A = heisC K (-(iτ)) A` and `i·(-iτ) = τ` give M1. KMS (`QM.Finite.kms`) at
`t = -iτ` reads `⟨A(τ) B⟩ = ⟨B A(τ - β)⟩` because `-iτ + iβ = -i(τ - β)`. For `0 < τ < β`,
`τ - β < 0` and `τ ≥ 0`, so
`G(τ - β) = -ζ ⟨B A(τ - β)⟩ = -ζ ⟨A(τ) B⟩ = ζ G(τ)`. At `τ = β` the identity fails in general
(`G(0) = -⟨AB⟩` while `ζ G(β) = -ζ⟨BA⟩ = G(0⁻)`), hence the strict inequalities. The jump:
`G(0) = -⟨AB⟩` (convention `0 ≤ τ`, see CONVENTIONS §2) and `G(0⁻) = -ζ⟨BA⟩`, so
`G(0) - G(0⁻) = -⟨AB - ζBA⟩` (`-⟨{A, B}⟩` for fermions). M2-jump needs continuity of
`τ ↦ heisIm K τ A`; `hK` may be unused there.

## 4. Lehmann representation and high-frequency tail (M4–M5)

```lean
-- M4
theorem matsubaraTransform_eq_sum (hK : K.IsHermitian) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ d)) {E : ι → ℝ}
    (hb : ∀ k, K *ᵥ WithLp.ofLp (b k) = (E k : ℂ) • WithLp.ofLp (b k))
    {β : ℝ} (hβ : 0 < β) {ζ : ℂ} {ω : ℝ} (hω : Complex.exp (I * ω * β) = ζ) (hω0 : ω ≠ 0)
    (A B : Matrix d d ℂ) :
    matsubaraTransform K β ζ A B ω =
      ∑ k, ∑ l, (((Real.exp (-β * E k) / ∑ m, Real.exp (-β * E m) : ℝ) : ℂ) -
          ζ * ((Real.exp (-β * E l) / ∑ m, Real.exp (-β * E m) : ℝ) : ℂ)) *
        ((star (WithLp.ofLp (b k)) ⬝ᵥ (A *ᵥ WithLp.ofLp (b l))) *
          (star (WithLp.ofLp (b l)) ⬝ᵥ (B *ᵥ WithLp.ofLp (b k)))) /
        (I * ω - ((E l : ℂ) - E k))

-- M5
theorem tendsto_mul_matsubaraTransform (hK : K.IsHermitian) {β : ℝ} (hβ : 0 < β) {ζ : ℂ}
    {ω : ℕ → ℝ} (hω : ∀ n, Complex.exp (I * ω n * β) = ζ) (hω0 : ∀ n, ω n ≠ 0)
    (hωt : Tendsto (fun n => |ω n|) atTop atTop) (A B : Matrix d d ℂ) :
    Tendsto (fun n => I * ω n * matsubaraTransform K β ζ A B (ω n)) atTop
      (𝓝 (trace (gibbs K β * (A * B)) - ζ * trace (gibbs K β * (B * A))))
```

Mathematics (M4). With `p_k = e^{-βE_k}/Z`, `Z = Σ_m e^{-βE_m}`, `A_kl = ⟨φ_k|A|φ_l⟩`:
`ρ_β = Σ_k p_k |φ_k⟩⟨φ_k|` (`QM.Finite.gibbs_eq_sum`), and inserting `Σ_l |φ_l⟩⟨φ_l| = 1`,
`G(τ) = -Σ_{k,l} p_k e^{τ(E_k - E_l)} A_kl B_lk` for `0 ≤ τ`. With `c = iω + E_k - E_l ≠ 0`
(because `ω ≠ 0`), `∫_0^β e^{cτ} dτ = (e^{cβ} - 1)/c` (Mathlib `integral_exp_mul_complex`), and
`e^{iωβ} = ζ`, `p_k e^{β(E_k - E_l)} = p_l` give the term `(p_k - ζ p_l) A_kl B_lk / (iω - (E_l - E_k))`.
The identity `p_k e^{β(E_k-E_l)} = p_l` also holds when `Z = 0` (both sides vanish), so no
`Nonempty` hypothesis is needed. On `[0, β]` the integrand is the `0 ≤ τ` branch everywhere,
including `τ = 0`, so `intervalIntegral.integral_congr` applies directly.

Mathematics (M5). By M4, `iω G(iω) = Σ_{k,l} c_kl · iω/(iω - Δ_kl)`, each factor tends to `1` as
`|ω| → ∞`, and `Σ_{k,l} (p_k - ζ p_l) A_kl B_lk = Tr(ρAB) - ζ Tr(ρBA)` (resolution of the identity
again). The sequence form covers both statistics and both signs of the frequencies.

Excluded on purpose: the bosonic zero frequency `ω = 0, ζ = 1`. There the terms with
`E_k = E_l` contribute `-β p_k A_kl B_lk` and the displayed formula (with Lean's `x / 0 = 0`) is
wrong; hence `hω0`.

## 5. Fermionic Matsubara sums (M6–M7)

Symmetric partial sums over `n ∈ [-N, N)` (`Finset.Ico (-(N : ℤ)) N`), which contain the pairs
`ω_n` and `ω_{-n-1} = -ω_n`. The series are only conditionally convergent; this summation order
is part of the statement.

```lean
-- M6
theorem tendsto_sum_inv_fermionFreq {β : ℝ} (hβ : 0 < β) (ε : ℝ) :
    Tendsto (fun N : ℕ => (β : ℂ)⁻¹ * ∑ n ∈ Finset.Ico (-(N : ℤ)) N, (I * fermionFreq β n - ε)⁻¹)
      atTop (𝓝 (((Real.exp (β * ε) + 1)⁻¹ - 1 / 2 : ℝ) : ℂ))

-- M7
theorem tendsto_sum_matsubaraTransform (hK : K.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (A B : Matrix d d ℂ) :
    Tendsto (fun N : ℕ => (β : ℂ)⁻¹ *
        ∑ n ∈ Finset.Ico (-(N : ℤ)) N, matsubaraTransform K β (-1) A B (fermionFreq β n))
      atTop (𝓝 ((trace (gibbs K β * (B * A)) - trace (gibbs K β * (A * B))) / 2))
```

Mathematics (M6), via Mathlib's cotangent series. Put `x = -1/2 - iβε/(2π)`; `Re x = -1/2`, so
`x ∉ ℤ` (`x ∈ Complex.integerComplement`). Then `iω_n - ε = (2πi/β)(n - x)` and

`(1/β) Σ_{n=-N}^{N-1} (iω_n - ε)⁻¹ = -(2πi)⁻¹ [S_N(x) - (x - N)⁻¹]`,
`S_N(x) = Σ_{n=-N}^{N} (x - n)⁻¹ = x⁻¹ + Σ_{j<N} ((x - (j+1))⁻¹ + (x + (j+1))⁻¹) → π cot(πx)`

(`tendsto_logDeriv_euler_cot_sub` or `cot_series_rep'` in
`Mathlib/Analysis/SpecialFunctions/Trigonometric/Cotangent.lean`), while `(x - N)⁻¹ → 0`. The limit
is `(i/2) cot(πx)`. With `πx = -π/2 - iβε/2`, `e^{iπx} = -i e^{βε/2}` and `e^{-iπx} = i e^{-βε/2}`,
so `cot(πx) = i tanh(βε/2)` (`Complex.cot_eq_exp_ratio`) and the limit is
`-tanh(βε/2)/2 = 1/(e^{βε} + 1) - 1/2`. Numerical check (β = 1, ε = 0.7): both sides `-0.16818`.

Mathematics (M7). By M4 with `ζ = -1` (M3 gives `hω`), `(1/β) Σ_n G(iω_n)` is a finite linear
combination of M6 sums with `ε = Δ_kl = E_l - E_k` and coefficients `(p_k + p_l) A_kl B_lk`.
Detailed balance `(p_k + p_l) f(Δ_kl) = p_l` (`f(Δ) = (e^{βΔ} + 1)⁻¹`) turns the limit into
`Σ_{k,l} (p_l - p_k) A_kl B_lk / 2 = (Tr(ρBA) - Tr(ρAB))/2 = (G(0⁺) + G(0⁻))/2`.

## 6. Analytic continuation to the retarded Green's function (M8)

In namespace `QM.Green` (file `QM/Green/Matsubara.lean`), `open QM.Finite QM.ManyBody`, `{M : ℕ}`:

```lean
-- M8
theorem matsubaraTransform_eq_greenState {H : FockOp M} (hH : H.IsHermitian)
    (hc : IsNumConserving H) {β : ℝ} (hβ : 0 < β) (μ : ℝ) (n : ℕ) (i j : Fin M) :
    matsubaraTransform (H - (μ : ℂ) • numTot) β (-1) (ann i) (cre j) (fermionFreq β n) =
      greenState H (gibbs (H - (μ : ℂ) • numTot) β) (I * fermionFreq β n + μ) i j
```

Meaning: the Matsubara function evolves in imaginary time with `K = H - μN̂`; `greenState` evolves
in real time with `H` alone, `G^R_ij(t) = -iθ(t) Tr(ρ {c_i(t), c_j†})`, `G_ij(z) = ∫_0^∞ e^{izt}
G^R_ij(t) dt` for `Im z > 0`. Since `c_i` lowers the particle number by one, the poles of the
Matsubara function `K_l - K_k = E_l - E_k - μ` are those of `G^R` shifted by `-μ`, hence
`z = μ + iω_n`. For `n : ℕ`, `ω_n ≥ π/β > 0`, so `Im z > 0` and `greenState` is the convergent
transform. Number conservation (`IsNumConserving H := Commute H numTot`) is necessary: without it
`ρ_β` is not diagonal in an eigenbasis of `H` and the identity fails.

Proof route. Take `numBasis hH` (orthonormal eigenbasis of `H` with definite particle numbers;
`numBasis_eigen hH hc`, `isNState_numBasisVec`); `mulVec_sub_numTot` makes it an eigenbasis of
`H - μN̂` with eigenvalues `E_k - μN_k`. Apply M4 with `ζ = -1`. On the other side use
`greenState_gibbs` and `greenEns_eq_pairs` (`Im z > 0`), and `pairWeight_eq_zero_of_num` to keep
only `N_l = N_k + 1`; the weights are `gibbsWeight β μ E N` (QM/Green/Thermal). The matrix elements
match because `(pairWeight b k l) i j = ⟨φ_k|c_i|φ_l⟩ ⟨φ_l|c_j†|φ_k⟩`.

## 7. Acceptance tests and project checks

| File | Checks |
|---|---|
| `tests/acceptance/MatsubaraBasic.lean` | the five definitions (`rfl`), M1, M2, M3 |
| `tests/acceptance/MatsubaraLehmann.lean` | M4, M5 |
| `tests/acceptance/MatsubaraSum.lean` | M6, M7 |
| `tests/acceptance/MatsubaraContinuation.lean` | M8 |
| `tests/acceptance/CHECKS` | hygiene (`--strict`), layering, module index, main results ⊂ blueprint |

Each acceptance item is `example <binders> : <statement> := name <explicit args>`, so the name, the
statement (up to definitional unfolding) and the order of the explicit arguments are fixed. Copy
the statements of §3–§6 literally; do not add hypotheses, do not make explicit arguments implicit
or vice versa. Held-out tests (not in the repository) use the same names and statements.

## 8. Documentation duties (Builder)

- Blueprint: a section for C4 in `blueprint/src/chapters/qm_green.tex` (or a new chapter included
  from `content.tex`) with `\lean{…}` for M2, M4, M6, M7, M8 and the definitions.
- If M7 or M8 is added to `docs/MAIN_RESULTS.md`, it must be in the blueprint (CHECKS enforces).
- `docs/ROADMAP.md`: C4 status, log line. `README.md`: optional one-line entry under Part I.
- `memory/<path>.md` for every new or edited file.

## 9. Out of scope

Fourier inversion `G(τ) = β⁻¹ Σ_n e^{-iω_nτ} G(iω_n)` (pointwise convergence at a jump);
the general residue formula for `β⁻¹ Σ_n g(iω_n)`; bosonic Matsubara sums; the negative-frequency
counterpart of M8 (`G^M(iω_n) = G^A(μ + iω_n)` for `ω_n < 0`); Baym–Mermin uniqueness of the
continuation; Luttinger–Ward and Baym–Kadanoff functionals (C5).
