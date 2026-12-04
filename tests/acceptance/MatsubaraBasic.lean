import QM.Finite.Matsubara

/-!
# Acceptance (lean_dft#1, C4): imaginary time, the Matsubara Green's function, frequencies

Specification: `SPEC.md` §2–§3. The definitions must be exactly the ones of `SPEC.md` (checked by
`rfl`); every theorem must be provided under the given name with the given explicit arguments.
-/

open QM.Finite

open QM QM.Finite Matrix Complex Filter Topology

variable {d : Type*} [Fintype d] [DecidableEq d]

/-! ### The definitions, verbatim -/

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

/-! ### Imaginary-time Heisenberg picture (M1) -/

/-- `A(τ) = e^{τK} A e^{-τK}`. -/
example (K : Matrix d d ℂ) (τ : ℝ) (A : Matrix d d ℂ) :
    heisIm K τ A = NormedSpace.exp ((τ : ℂ) • K) * A * NormedSpace.exp ((-(τ : ℂ)) • K) :=
  heisIm_eq_exp K τ A

example (K A : Matrix d d ℂ) : heisIm K 0 A = A := heisIm_zero K A

/-- Group law `A(τ + σ) = (A(σ))(τ)`. -/
example (K : Matrix d d ℂ) (τ σ : ℝ) (A : Matrix d d ℂ) :
    heisIm K (τ + σ) A = heisIm K τ (heisIm K σ A) := heisIm_add K τ σ A

/-! ### KMS ⇒ (anti)periodicity and the jump at `τ = 0` (M2) -/

/-- `G(τ - β) = ζ G(τ)` for `0 < τ < β`: antiperiodic for fermions (`ζ = -1`), periodic for
bosons (`ζ = 1`). -/
example {K : Matrix d d ℂ} (hK : K.IsHermitian) (β : ℝ) (ζ : ℂ) (A B : Matrix d d ℂ) {τ : ℝ}
    (h0 : 0 < τ) (hβ : τ < β) :
    matsubaraGreen K β ζ A B (τ - β) = ζ * matsubaraGreen K β ζ A B τ :=
  matsubaraGreen_sub_beta hK β ζ A B h0 hβ

/-- `G(0⁻) = -ζ ⟨B A⟩`; with `G(0) = -⟨A B⟩` the jump is `-⟨A B - ζ B A⟩`. -/
example {K : Matrix d d ℂ} (hK : K.IsHermitian) (β : ℝ) (ζ : ℂ) (A B : Matrix d d ℂ) :
    Tendsto (matsubaraGreen K β ζ A B) (𝓝[<] 0)
      (𝓝 (-(ζ * trace (gibbs K β * (B * A))))) :=
  tendsto_matsubaraGreen_nhdsLT_zero hK β ζ A B

/-! ### Matsubara frequencies (M3) -/

example {β : ℝ} (hβ : β ≠ 0) (n : ℤ) : Complex.exp (I * fermionFreq β n * β) = -1 :=
  cexp_fermionFreq hβ n

example {β : ℝ} (hβ : β ≠ 0) (n : ℤ) : Complex.exp (I * bosonFreq β n * β) = 1 :=
  cexp_bosonFreq hβ n
