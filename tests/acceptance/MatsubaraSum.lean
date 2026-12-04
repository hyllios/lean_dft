import QM.Finite.Matsubara

/-!
# Acceptance (lean_dft#1, C4): fermionic Matsubara sums

Specification: `SPEC.md` §5. Symmetric partial sums over `n ∈ [-N, N)`, so that the pairs
`ω_n`, `ω_{-n-1} = -ω_n` are always both included:

* `(1/β) Σ_n 1 / (iω_n - ε) → f(ε) - 1/2` with the Fermi function `f(ε) = 1 / (e^{βε} + 1)`;
* `(1/β) Σ_n G(iω_n) → (G(0⁺) + G(0⁻)) / 2 = (⟨B A⟩ - ⟨A B⟩) / 2` for `ζ = -1`.
-/

open QM.Finite

open QM QM.Finite Matrix Complex Filter Topology

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **Scalar fermionic Matsubara sum** (M6): the Mittag-Leffler expansion of `tanh(βε/2)`. -/
example {β : ℝ} (hβ : 0 < β) (ε : ℝ) :
    Tendsto (fun N : ℕ => (β : ℂ)⁻¹ * ∑ n ∈ Finset.Ico (-(N : ℤ)) N, (I * fermionFreq β n - ε)⁻¹)
      atTop (𝓝 (((Real.exp (β * ε) + 1)⁻¹ - 1 / 2 : ℝ) : ℂ)) :=
  tendsto_sum_inv_fermionFreq hβ ε

/-- **Matsubara sum of the Green's function** (M7): the mean of the two one-sided limits at
`τ = 0`. -/
example {K : Matrix d d ℂ} (hK : K.IsHermitian) {β : ℝ} (hβ : 0 < β) (A B : Matrix d d ℂ) :
    Tendsto (fun N : ℕ => (β : ℂ)⁻¹ *
        ∑ n ∈ Finset.Ico (-(N : ℤ)) N, matsubaraTransform K β (-1) A B (fermionFreq β n))
      atTop (𝓝 ((trace (gibbs K β * (B * A)) - trace (gibbs K β * (A * B))) / 2)) :=
  tendsto_sum_matsubaraTransform hK hβ A B
