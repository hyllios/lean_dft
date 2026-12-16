/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Spectroscopy.Moments
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Recovering strictly positive lines from the Kubo kernel

## Main results

* `cross_derivative` handles two different probes in either order.
* `positive_lines` recovers the weights from the first twice-as-many time derivatives.
-/

namespace QM.Finite.Spectroscopy

open Complex Matrix
noncomputable section

variable {d e : Type*} [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
  {H ρ A B : Mat d} {K σ C D : Mat e}

/-- Both probe orders survive in the causal commutator. -/
lemma cross_derivative (hl : ρ * H = 0) (hr : H * ρ = 0) (A B : Mat d) (n : ℕ) :
    iteratedDeriv n (signal H ρ A B) 0 = (-I * I ^ n) *
      ((-1)^n * expect ρ (A * H ^ n * B) - expect ρ (B * H ^ n * A)) := by
  rw [signal_derivative, expect, expect, expect, Matrix.mul_sub, trace_sub,
    ← Matrix.mul_assoc, left hl, Matrix.smul_mul, trace_smul,
    trace_mul_comm ρ, Matrix.mul_assoc B, right hr, Matrix.mul_smul, trace_smul,
    ← Matrix.mul_assoc B, trace_mul_comm _ ρ]
  rw [show (-I) ^ n = (-1 : ℂ) ^ n * I ^ n by rw [← mul_pow, neg_one_mul]]
  simp only [smul_eq_mul, Matrix.mul_assoc]
  ring

variable {m : ℕ} {ω : Fin m → ℝ} {a b c f : Fin m → ℂ}

/-- A common spectral grid may include unused frequencies with zero weight. -/
def Cross (H ρ A B : Mat d) (ω : Fin m → ℝ) (a : Fin m → ℂ) : Prop :=
  ∀ n : ℕ, expect ρ (A * H ^ n * B) = ∑ k, a k * (ω k : ℂ)^n

lemma jet (hl : ρ * H = 0) (hr : H * ρ = 0)
    (ha : Cross H ρ A B ω a) (hb : Cross H ρ B A ω b) (n : ℕ) :
    iteratedDeriv n (signal H ρ A B) 0 = (-I * I ^ n) *
      ∑ k, ((-1)^n * a k - b k) * (ω k : ℂ)^n := by
  rw [cross_derivative hl hr, ha, hb, Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem positive_lines (ho : Function.Injective ω) (hp : ∀ i, 0 < ω i)
    (hl : ρ * H = 0) (hr : H * ρ = 0) (kl : σ * K = 0) (kr : K * σ = 0)
    (ha : Cross H ρ A B ω a) (hb : Cross H ρ B A ω b)
    (hc : Cross K σ C D ω c) (hf : Cross K σ D C ω f) :
    (∀ n < 2 * m, iteratedDeriv n (signal H ρ A B) 0 =
      iteratedDeriv n (signal K σ C D) 0) ↔ a = c ∧ b = f := by
  constructor
  · intro h
    have hi : Function.Injective (fun i => (ω i : ℂ)^2) := by
      intro i j he
      dsimp only at he
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_inj] at he
      apply ho
      nlinarith [hp i, hp j]
    have zero (n : ℕ) (hn : n < 2 * m) :
        ∑ k, (((-1)^n * a k - b k) - ((-1)^n * c k - f k)) * (ω k : ℂ)^n = 0 := by
      have hh := h n hn
      rw [jet hl hr ha hb, jet kl kr hc hf] at hh
      simp only [sub_mul, Finset.sum_sub_distrib] at hh ⊢
      exact sub_eq_zero.mpr (mul_left_cancel₀
        (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (pow_ne_zero _ I_ne_zero)) hh)
    have even : (fun k => (a k - b k) - (c k - f k)) = 0 := by
      apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hi
      intro i
      simpa only [pow_mul, neg_sq, one_pow, one_mul] using zero (2*i.val) (by omega)
    have odd : (fun k => ((-a k - b k) - (-c k - f k)) * (ω k : ℂ)) = 0 := by
      apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hi
      intro i
      have hz := zero (2*i.val+1) (by omega)
      simp only [pow_succ _ (2*i.val), pow_mul, neg_sq, one_pow, one_mul, neg_one_mul] at hz
      simpa only [mul_assoc, mul_comm (ω _ : ℂ)] using hz
    have pair (k) : a k = c k ∧ b k = f k := by
      have e : (a k - b k) - (c k - f k) = 0 := congrFun even k
      have o : (-a k - b k) - (-c k - f k) = 0 :=
        (mul_eq_zero.mp (congrFun odd k)).resolve_right (ofReal_ne_zero.mpr (hp k).ne')
      constructor
      · linear_combination (e - o) / 2
      · linear_combination -(e + o) / 2
    exact ⟨funext fun k => (pair k).1, funext fun k => (pair k).2⟩
  · rintro ⟨rfl, rfl⟩ n _
    rw [jet hl hr ha hb, jet kl kr hc hf]

end

end QM.Finite.Spectroscopy
