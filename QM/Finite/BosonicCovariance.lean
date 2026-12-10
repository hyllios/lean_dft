/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Finite.Matsubara
import QM.Finite.Qubit

/-!
# Static Matsubara covariance of a conserved observable

Use the positive ordered correlation convention. On the thermal interval the
repository's bosonic Green function is minus the ordered expectation.
Subtract the product of means before taking the Fourier coefficient.

## Main results

* `connectedBosonMode_of_commute` gives the zero-mode contribution for a
  conserved first observable and arbitrary second observable.
* `hasSum_connectedBosonMode_of_commute` recovers the equal-time covariance.
* `degenerateQubit_connectedBosonMode` gives a two-state example with variance one.
-/

namespace QM.Finite

open Matrix Complex

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Equal-time connected correlation in the Gibbs state. For a Hermitian
observable paired with itself this is its thermal variance. -/
noncomputable def gibbsCovariance (K : Matrix d d ℂ) (β : ℝ) (A B : Matrix d d ℂ) : ℂ :=
  expect (gibbs K β) (A * B) - expect (gibbs K β) A * expect (gibbs K β) B

/-- Unnormalized Fourier coefficient of the connected positive bosonic correlation. -/
noncomputable def connectedBosonMode (K : Matrix d d ℂ) (β : ℝ) (A B : Matrix d d ℂ)
    (n : ℤ) : ℂ :=
  ∫ τ in (0 : ℝ)..β, Complex.exp (I * bosonFreq β n * τ) *
    (-matsubaraGreen K β 1 A B τ - expect (gibbs K β) A * expect (gibbs K β) B)

private lemma heisIm_of_commute {K A : Matrix d d ℂ} (h : Commute K A) (τ : ℝ) :
    heisIm K τ A = A := by
  rw [heisIm_eq_exp, ((h.smul_left (τ : ℂ)).exp_left).eq, Matrix.mul_assoc,
    exp_smul_mul_exp_smul]
  simp

private lemma integral_boson_phase {β : ℝ} (hβ : 0 < β) (n : ℤ) :
    (∫ τ in (0 : ℝ)..β, Complex.exp (I * bosonFreq β n * τ)) =
      if n = 0 then (β : ℂ) else 0 := by
  by_cases hn : n = 0
  · subst n
    simp [bosonFreq]
  · have hω : bosonFreq β n ≠ 0 := by
      unfold bosonFreq
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hn))
        Real.pi_ne_zero) hβ.ne'
    rw [integral_exp_mul_complex (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hω)),
      cexp_bosonFreq hβ.ne', ite_eq_right hn]
    simp

theorem connectedBosonMode_of_commute {K A : Matrix d d ℂ} (h : Commute K A)
    {β : ℝ} (hβ : 0 < β) (B : Matrix d d ℂ) (n : ℤ) :
    connectedBosonMode K β A B n = if n = 0 then β * gibbsCovariance K β A B else 0 := by
  unfold connectedBosonMode
  rw [intervalIntegral.integral_congr (g := fun τ =>
    Complex.exp (I * bosonFreq β n * τ) * gibbsCovariance K β A B) ?_,
    intervalIntegral.integral_mul_const, integral_boson_phase hβ]
  · split_ifs <;> simp
  · intro τ hτ
    rw [Set.uIcc_of_le hβ.le] at hτ
    simp [matsubaraGreen, hτ.1, heisIm_of_commute h, gibbsCovariance, expect, Matrix.mul_assoc]

/-- The normalized sum over all integer frequencies recovers the connected
covariance, including the full variance when `B = A`. -/
theorem hasSum_connectedBosonMode_of_commute {K A : Matrix d d ℂ} (h : Commute K A)
    {β : ℝ} (hβ : 0 < β) (B : Matrix d d ℂ) :
    HasSum (fun n : ℤ => connectedBosonMode K β A B n / β) (gibbsCovariance K β A B) := by
  convert hasSum_ite_eq (0 : ℤ) (gibbsCovariance K β A B) using 1
  funext n
  rw [connectedBosonMode_of_commute h hβ]
  by_cases hn : n = 0 <;> simp [hn, ofReal_ne_zero.mpr hβ.ne']

/-- For a fully degenerate qubit, `1 + σₓ` has mean one and variance one.
Its off-diagonal entries connect distinct states of equal energy. -/
theorem degenerateQubit_connectedBosonMode {β : ℝ} (hβ : 0 < β) (n : ℤ) :
    connectedBosonMode 0 β (1 + pauliX.mat) (1 + pauliX.mat) n =
      if n = 0 then (β : ℂ) else 0 := by
  rw [connectedBosonMode_of_commute (Commute.zero_left _) hβ]
  have hb : boltzmann (0 : Matrix (Fin 2) (Fin 2) ℂ) β = 1 := by
    rw [boltzmann_eq_exp (Matrix.isHermitian_zero)]
    simp
  have hc : gibbsCovariance 0 β (1 + pauliX.mat) (1 + pauliX.mat) = 1 := by
    simp [gibbsCovariance, expect, gibbs, partitionFn, hb, pauliX_eq,
      smul_eq_mul, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]
    norm_num
  rw [hc, mul_one]

end QM.Finite
