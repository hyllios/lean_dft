/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Finite.Gibbs

/-!
# The KMS condition

For a Hermitian `K` the Heisenberg picture extends to complex times,
`A(t) = e^{iKt} A e^{-iKt}` with `t ∈ ℂ`. The Gibbs state `ρ_β = e^{-βK}/Z` satisfies the
**Kubo–Martin–Schwinger condition** `⟨A(t) B⟩_β = ⟨B A(t + iβ)⟩_β`, and it is the only state that
does.

## Main definitions

* `QM.Finite.heisC K t A = e^{iKt} A e^{-iKt}` for complex `t` (**G-D3**).

## Main results

* `boltzmann_eq_exp`: `e^{-βK}` (functional calculus) is the matrix exponential `exp(-βK)`.
* `differentiable_kms` (**B4.4(a)**): `t ↦ Tr(ρ_β A(t) B)` is entire.
* `kms` (**B4.4(b)**, KMS condition): `Tr(ρ_β A(t) B) = Tr(ρ_β B A(t + iβ))` for all `t ∈ ℂ`.
* `eq_gibbs_of_kms` (**B4.5**): a matrix of trace one with `Tr(ρ A B) = Tr(ρ B A(iβ))` for all
  `A`, `B` is the Gibbs state.
-/

namespace QM.Finite

open Matrix Complex

variable {d : Type*} [Fintype d] [DecidableEq d] {K : Matrix d d ℂ}

/-- **G-D3**: the Heisenberg picture at complex time, `A(t) = e^{iKt} A e^{-iKt}`. -/
noncomputable def heisC (K : Matrix d d ℂ) (t : ℂ) (A : Matrix d d ℂ) : Matrix d d ℂ :=
  NormedSpace.exp ((I * t) • K) * A * NormedSpace.exp ((-(I * t)) • K)

/-- `e^{aK} e^{bK} = e^{(a + b)K}`. -/
lemma exp_smul_mul_exp_smul (K : Matrix d d ℂ) (a b : ℂ) :
    NormedSpace.exp (a • K) * NormedSpace.exp (b • K) = NormedSpace.exp ((a + b) • K) := by
  rw [add_smul, Matrix.exp_add_of_commute]
  exact ((Commute.refl K).smul_left a).smul_right b

lemma exp_smul_commute (K : Matrix d d ℂ) (a b : ℂ) :
    Commute (NormedSpace.exp (a • K)) (NormedSpace.exp (b • K)) := by
  rw [Commute, SemiconjBy, exp_smul_mul_exp_smul, exp_smul_mul_exp_smul, add_comm]

/-- `e^{-βK}` is the matrix exponential `exp(-βK)`. -/
theorem boltzmann_eq_exp (hK : K.IsHermitian) (β : ℝ) :
    boltzmann K β = NormedSpace.exp (((-β : ℝ) : ℂ) • K) := by
  have hb := mulVec_eigenvectorBasis' hK
  rw [boltzmann_eq_sum hK hK.eigenvectorBasis hb,
    hK.exp_smul_eq_sum hK.eigenvectorBasis (E := hK.eigenvalues) hb]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  push_cast
  ring_nf
  rfl

/-- The Gibbs state is `Z⁻¹ exp(-βK)`. -/
lemma gibbs_eq_exp (hK : K.IsHermitian) (β : ℝ) :
    gibbs K β = ((partitionFn K β : ℂ))⁻¹ • NormedSpace.exp (((-β : ℝ) : ℂ) • K) := by
  rw [gibbs, boltzmann_eq_exp hK]

/-- **B4.4(a)**: `t ↦ Tr(ρ_β A(t) B)` is entire. -/
theorem differentiable_kms (hK : K.IsHermitian) (β : ℝ) (A B : Matrix d d ℂ) :
    Differentiable ℂ fun t : ℂ => trace (gibbs K β * heisC K t A * B) := by
  have hb := mulVec_eigenvectorBasis' hK
  simp only [heisC, hK.exp_smul_eq_sum hK.eigenvectorBasis (E := hK.eigenvalues) hb,
    ← Complex.exp_eq_exp_ℂ, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    trace_sum, trace_smul, smul_eq_mul]
  fun_prop

/-- **B4.4(b) (KMS condition)**: `⟨A(t) B⟩_β = ⟨B A(t + iβ)⟩_β` for every complex `t`. -/
theorem kms (hK : K.IsHermitian) (β : ℝ) (A B : Matrix d d ℂ) (t : ℂ) :
    trace (gibbs K β * heisC K t A * B) = trace (gibbs K β * B * heisC K (t + I * β) A) := by
  set X : ℂ → Matrix d d ℂ := fun s => NormedSpace.exp (s • K)
  have hX : ∀ a b, X a * X b = X (a + b) := exp_smul_mul_exp_smul K
  have h1 : X (I * (t + I * β)) = X (I * t) * X (-β) := by
    rw [hX]; congr 1; ring_nf; rw [I_sq]; ring
  have h2 : X (-(I * (t + I * β))) = X (-(I * t)) * X β := by
    rw [hX]; congr 1; ring_nf; rw [I_sq]; ring
  have h0 : X β * X (-β) = 1 := by rw [hX, add_neg_cancel]; simp [X]
  have hc : X (I * t) * X (-β) = X (-β) * X (I * t) := by rw [hX, hX, add_comm]
  rw [gibbs_eq_exp hK]
  change trace ((_ • X (-β)) * (X (I * t) * A * X (-(I * t))) * B) =
    trace ((_ • X (-β)) * B * (X (I * (t + I * β)) * A * X (-(I * (t + I * β)))))
  rw [h1, h2]
  simp only [Matrix.smul_mul, trace_smul]
  congr 1
  symm
  calc trace (X (-β) * B * (X (I * t) * X (-β) * A * (X (-(I * t)) * X β)))
      = trace ((X (-β) * B * (X (I * t) * X (-β) * A * X (-(I * t)))) * X β) := by
        simp only [Matrix.mul_assoc]
    _ = trace (X β * X (-β) * (B * (X (I * t) * X (-β) * A * X (-(I * t))))) := by
        rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
    _ = trace (B * (X (-β) * X (I * t) * A * X (-(I * t)))) := by
        rw [h0, Matrix.one_mul, hc]
    _ = trace ((X (-β) * X (I * t) * A * X (-(I * t))) * B) := trace_mul_comm _ _
    _ = trace (X (-β) * (X (I * t) * A * X (-(I * t))) * B) := by
        simp only [Matrix.mul_assoc]

omit [DecidableEq d] in
/-- The trace pairing is nondegenerate: if `Tr(M A) = Tr(N A)` for all `A`, then `M = N`. -/
lemma eq_of_trace_mul_eq {M N : Matrix d d ℂ} (h : ∀ A, trace (M * A) = trace (N * A)) :
    M = N := by
  classical
  ext i j
  have := h (single j i 1)
  rw [trace_mul_single, trace_mul_single] at this
  simpa using this

/-- **B4.5 (KMS characterizes the Gibbs state)**: if `ρ` has trace one and
`Tr(ρ A B) = Tr(ρ B A(iβ))` for all `A`, `B`, then `ρ = ρ_β`. -/
theorem eq_gibbs_of_kms [Nonempty d] (hK : K.IsHermitian) (β : ℝ) {ρ : Matrix d d ℂ}
    (hρ : trace ρ = 1) (h : ∀ A B, trace (ρ * A * B) = trace (ρ * B * heisC K (I * β) A)) :
    ρ = gibbs K β := by
  set X : ℂ → Matrix d d ℂ := fun s => NormedSpace.exp (s • K)
  have hX : ∀ a b, X a * X b = X (a + b) := exp_smul_mul_exp_smul K
  have h0 : ∀ a, X a * X (-a) = 1 := fun a => by rw [hX, add_neg_cancel]; simp [X]
  have hiβ : I * (I * β) = -β := by ring_nf; rw [I_sq]; ring
  have h0' : X (-β) * X β = 1 := by simpa using h0 (-β)
  -- `B ρ = X(β) ρ B X(-β)` for all `B`
  have hB : ∀ B, B * ρ = X β * ρ * B * X (-β) := by
    intro B
    refine eq_of_trace_mul_eq fun A => ?_
    have hh : heisC K (I * β) A = X (-β) * A * X β := by
      rw [heisC, hiβ, neg_neg]
    have := h A B
    rw [hh] at this
    calc trace (B * ρ * A) = trace (ρ * A * B) := by
          rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
      _ = trace (ρ * B * (X (-β) * A * X β)) := this
      _ = trace (X β * ρ * B * X (-β) * A) := by
          rw [show ρ * B * (X (-β) * A * X β) = (ρ * B * X (-β) * A) * X β by
            simp only [Matrix.mul_assoc], trace_mul_comm]
          simp only [Matrix.mul_assoc]
  -- `Y = ρ X(β)` commutes with everything
  have hc : ρ * X β = X β * ρ := by
    have := hB 1
    rw [Matrix.one_mul, Matrix.mul_one] at this
    calc ρ * X β = X β * ρ * X (-β) * X β := by rw [← this]
      _ = X β * ρ := by rw [Matrix.mul_assoc, h0', Matrix.mul_one]
  have hY : ∀ B, Commute B (ρ * X β) := by
    intro B
    rw [Commute, SemiconjBy, ← Matrix.mul_assoc, hB, hc]
    simp only [Matrix.mul_assoc]
    rw [h0', Matrix.mul_one]
  obtain ⟨c, hcY⟩ := mem_range_scalar_of_commute_single fun i j _ => hY (single i j 1)
  have hρc : ρ = c • X (-β) := by
    calc ρ = ρ * X β * X (-β) := by rw [Matrix.mul_assoc, h0, Matrix.mul_one]
      _ = c • X (-β) := by
        rw [← hcY, scalar_apply, ← smul_one_eq_diagonal, Matrix.smul_mul, Matrix.one_mul]
  have htr := hρ
  rw [hρc, trace_smul, ← show boltzmann K β = X (-β) by
    rw [boltzmann_eq_exp hK]; push_cast; rfl, trace_boltzmann hK, smul_eq_mul] at htr
  have hZ : (partitionFn K β : ℂ) ≠ 0 := by exact_mod_cast (partitionFn_pos hK β).ne'
  rw [hρc, gibbs_eq_exp hK, eq_inv_of_mul_eq_one_left htr]
  push_cast
  rfl

end QM.Finite
