import QM.Finite.Matsubara
import QM.Green.Matsubara

/-!
# Regression test (lean_dft#4): Matsubara API namespace contract (`QM.Finite` / `QM.Green`)

Verifies that all five definitions and theorems M1–M8 from `SPEC.md` (plus `gibbs` from the
Issue #4 reproducer):
1. Resolve under their exact fully-qualified namespaces (`QM.Finite` and `QM.Green`) without any
   `open QM` or `open QM.Finite`.
2. Elaborate when opening only `QM.Finite` (and `QM.ManyBody QM.Green` for M8), matching the
   updated `SPEC.md` and held-out contract without relying on bare `open QM`.
3. Do not leave stale aliases in bare namespace `QM` (per `docs/AGENTS.md` §5).
-/

/-! ### 1. Exact fully-qualified resolution (no `open QM*`) -/

section FullyQualified

variable {d : Type*} [Fintype d] [DecidableEq d]

-- Supporting Gibbs/KMS declarations and §2 definitions in `QM.Finite`
noncomputable example := @QM.Finite.gibbs
noncomputable example := @QM.Finite.heisC
noncomputable example := @QM.Finite.kms
noncomputable example := @QM.Finite.gibbs_eq_sum
noncomputable example := @QM.Finite.heisIm
noncomputable example := @QM.Finite.matsubaraGreen
noncomputable example := @QM.Finite.matsubaraTransform
noncomputable example := @QM.Finite.fermionFreq
noncomputable example := @QM.Finite.bosonFreq

-- M1–M3 in `QM.Finite`
example := @QM.Finite.heisIm_eq_exp
example := @QM.Finite.heisIm_zero
example := @QM.Finite.heisIm_add
example := @QM.Finite.matsubaraGreen_sub_beta
example := @QM.Finite.tendsto_matsubaraGreen_nhdsLT_zero
example := @QM.Finite.cexp_fermionFreq
example := @QM.Finite.cexp_bosonFreq

-- M4–M5 in `QM.Finite`
example := @QM.Finite.matsubaraTransform_eq_sum
example := @QM.Finite.tendsto_mul_matsubaraTransform

-- M6–M7 in `QM.Finite`
example := @QM.Finite.tendsto_sum_inv_fermionFreq
example := @QM.Finite.tendsto_sum_matsubaraTransform

-- M8 in `QM.Green`
example := @QM.Green.matsubaraTransform_eq_greenState

end FullyQualified

/-! ### 2. Resolution with `open QM.Finite` alone (no `open QM`) -/

section OpenQMFiniteOnly

open QM.Finite QM.ManyBody QM.Green Matrix Complex Filter Topology

variable {d : Type*} [Fintype d] [DecidableEq d]

-- Definitions (§2)
example (K : Matrix d d ℂ) (τ : ℝ) (A : Matrix d d ℂ) :
    heisIm K τ A = heisC K (-(I * τ)) A := rfl
example (K : Matrix d d ℂ) (β : ℝ) (ζ : ℂ) (A B : Matrix d d ℂ) (τ : ℝ) :
    matsubaraGreen K β ζ A B τ =
      if 0 ≤ τ then -trace (gibbs K β * heisIm K τ A * B)
      else -(ζ * trace (gibbs K β * B * heisIm K τ A)) := rfl
example (K : Matrix d d ℂ) (β : ℝ) (ζ : ℂ) (A B : Matrix d d ℂ) (ω : ℝ) :
    matsubaraTransform K β ζ A B ω =
      ∫ τ in (0 : ℝ)..β, Complex.exp (I * ω * τ) * matsubaraGreen K β ζ A B τ := rfl
example (β : ℝ) (n : ℤ) : fermionFreq β n = (2 * n + 1) * Real.pi / β := rfl
example (β : ℝ) (n : ℤ) : bosonFreq β n = 2 * n * Real.pi / β := rfl

-- M1–M3
example (K : Matrix d d ℂ) (τ : ℝ) (A : Matrix d d ℂ) :
    heisIm K τ A = NormedSpace.exp ((τ : ℂ) • K) * A * NormedSpace.exp ((-(τ : ℂ)) • K) :=
  heisIm_eq_exp K τ A
example (K A : Matrix d d ℂ) : heisIm K 0 A = A := heisIm_zero K A
example (K : Matrix d d ℂ) (τ σ : ℝ) (A : Matrix d d ℂ) :
    heisIm K (τ + σ) A = heisIm K τ (heisIm K σ A) := heisIm_add K τ σ A
example {K : Matrix d d ℂ} (hK : K.IsHermitian) (β : ℝ) (ζ : ℂ) (A B : Matrix d d ℂ) {τ : ℝ}
    (h0 : 0 < τ) (hβ : τ < β) :
    matsubaraGreen K β ζ A B (τ - β) = ζ * matsubaraGreen K β ζ A B τ :=
  matsubaraGreen_sub_beta hK β ζ A B h0 hβ
example {K : Matrix d d ℂ} (hK : K.IsHermitian) (β : ℝ) (ζ : ℂ) (A B : Matrix d d ℂ) :
    Tendsto (matsubaraGreen K β ζ A B) (𝓝[<] 0)
      (𝓝 (-(ζ * trace (gibbs K β * (B * A))))) :=
  tendsto_matsubaraGreen_nhdsLT_zero hK β ζ A B
example {β : ℝ} (hβ : β ≠ 0) (n : ℤ) : Complex.exp (I * fermionFreq β n * β) = -1 :=
  cexp_fermionFreq hβ n
example {β : ℝ} (hβ : β ≠ 0) (n : ℤ) : Complex.exp (I * bosonFreq β n * β) = 1 :=
  cexp_bosonFreq hβ n

-- M4–M5
example {K : Matrix d d ℂ} (hK : K.IsHermitian) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ d)) {E : ι → ℝ}
    (hb : ∀ k, K *ᵥ WithLp.ofLp (b k) = (E k : ℂ) • WithLp.ofLp (b k))
    {β : ℝ} (hβ : 0 < β) {ζ : ℂ} {ω : ℝ} (hω : Complex.exp (I * ω * β) = ζ) (hω0 : ω ≠ 0)
    (A B : Matrix d d ℂ) :
    matsubaraTransform K β ζ A B ω =
      ∑ k, ∑ l, (((Real.exp (-β * E k) / ∑ m, Real.exp (-β * E m) : ℝ) : ℂ) -
          ζ * ((Real.exp (-β * E l) / ∑ m, Real.exp (-β * E m) : ℝ) : ℂ)) *
        ((star (WithLp.ofLp (b k)) ⬝ᵥ (A *ᵥ WithLp.ofLp (b l))) *
          (star (WithLp.ofLp (b l)) ⬝ᵥ (B *ᵥ WithLp.ofLp (b k)))) /
        (I * ω - ((E l : ℂ) - E k)) :=
  matsubaraTransform_eq_sum hK b hb hβ hω hω0 A B
example {K : Matrix d d ℂ} (hK : K.IsHermitian) {β : ℝ} (hβ : 0 < β) {ζ : ℂ}
    {ω : ℕ → ℝ} (hω : ∀ n, Complex.exp (I * ω n * β) = ζ) (hω0 : ∀ n, ω n ≠ 0)
    (hωt : Tendsto (fun n => |ω n|) atTop atTop) (A B : Matrix d d ℂ) :
    Tendsto (fun n => I * ω n * matsubaraTransform K β ζ A B (ω n)) atTop
      (𝓝 (trace (gibbs K β * (A * B)) - ζ * trace (gibbs K β * (B * A)))) :=
  tendsto_mul_matsubaraTransform hK hβ hω hω0 hωt A B

-- M6–M7
example {β : ℝ} (hβ : 0 < β) (ε : ℝ) :
    Tendsto (fun N : ℕ => (β : ℂ)⁻¹ * ∑ n ∈ Finset.Ico (-(N : ℤ)) N, (I * fermionFreq β n - ε)⁻¹)
      atTop (𝓝 (((Real.exp (β * ε) + 1)⁻¹ - 1 / 2 : ℝ) : ℂ)) :=
  tendsto_sum_inv_fermionFreq hβ ε
example {K : Matrix d d ℂ} (hK : K.IsHermitian) {β : ℝ} (hβ : 0 < β) (A B : Matrix d d ℂ) :
    Tendsto (fun N : ℕ => (β : ℂ)⁻¹ *
        ∑ n ∈ Finset.Ico (-(N : ℤ)) N, matsubaraTransform K β (-1) A B (fermionFreq β n))
      atTop (𝓝 ((trace (gibbs K β * (B * A)) - trace (gibbs K β * (A * B))) / 2)) :=
  tendsto_sum_matsubaraTransform hK hβ A B

-- M8
example {M : ℕ} {H : FockOp M} (hH : H.IsHermitian) (hc : IsNumConserving H) {β : ℝ}
    (hβ : 0 < β) (μ : ℝ) (n : ℕ) (i j : Fin M) :
    matsubaraTransform (H - (μ : ℂ) • numTot) β (-1) (ann i) (cre j) (fermionFreq β n) =
      greenState H (gibbs (H - (μ : ℂ) • numTot) β) (I * fermionFreq β n + μ) i j :=
  matsubaraTransform_eq_greenState hH hc hβ μ n i j

end OpenQMFiniteOnly

/-! ### 3. Environment audit: exact presence in `QM.Finite`/`QM.Green` and no aliases in `QM` -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let expected : List Name := [
    `QM.Finite.gibbs,
    `QM.Finite.heisC,
    `QM.Finite.kms,
    `QM.Finite.gibbs_eq_sum,
    `QM.Finite.heisIm,
    `QM.Finite.matsubaraGreen,
    `QM.Finite.matsubaraTransform,
    `QM.Finite.fermionFreq,
    `QM.Finite.bosonFreq,
    `QM.Finite.heisIm_eq_exp,
    `QM.Finite.heisIm_zero,
    `QM.Finite.heisIm_add,
    `QM.Finite.matsubaraGreen_sub_beta,
    `QM.Finite.tendsto_matsubaraGreen_nhdsLT_zero,
    `QM.Finite.cexp_fermionFreq,
    `QM.Finite.cexp_bosonFreq,
    `QM.Finite.matsubaraTransform_eq_sum,
    `QM.Finite.tendsto_mul_matsubaraTransform,
    `QM.Finite.tendsto_sum_inv_fermionFreq,
    `QM.Finite.tendsto_sum_matsubaraTransform,
    `QM.Green.matsubaraTransform_eq_greenState
  ]
  for n in expected do
    unless env.contains n do
      throwError "expected declaration missing from environment: {n}"
  let forbiddenBareQM : List Name := [
    `QM.gibbs,
    `QM.heisC,
    `QM.kms,
    `QM.gibbs_eq_sum,
    `QM.heisIm,
    `QM.matsubaraGreen,
    `QM.matsubaraTransform,
    `QM.fermionFreq,
    `QM.bosonFreq,
    `QM.heisIm_eq_exp,
    `QM.heisIm_zero,
    `QM.heisIm_add,
    `QM.matsubaraGreen_sub_beta,
    `QM.tendsto_matsubaraGreen_nhdsLT_zero,
    `QM.cexp_fermionFreq,
    `QM.cexp_bosonFreq,
    `QM.matsubaraTransform_eq_sum,
    `QM.tendsto_mul_matsubaraTransform,
    `QM.tendsto_sum_inv_fermionFreq,
    `QM.tendsto_sum_matsubaraTransform
  ]
  for n in forbiddenBareQM do
    if env.contains n then
      throwError "unexpected legacy alias in namespace QM: {n}"
