/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Kubo
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Short-time derivatives of the Kubo response

The right-hand germ at the origin is evaluated by the smooth commutator
extension. The Hamiltonian in the moment formula is shifted by the energy
of the state.

## Main results

* `expectation_derivative` evaluates all time derivatives by commutators.
* `retarded_agrees` identifies the smooth extension on nonnegative times.
* `moment_derivative` reduces the response derivatives to power moments.
-/

namespace QM.Finite.Spectroscopy

open Matrix Complex
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {d : Type*} [Fintype d] [DecidableEq d]

abbrev Mat (d : Type*) := Matrix d d ℂ

def step (H A : Mat d) := I • (H * A - A * H)

def signal (H ρ A B : Mat d) (t : ℝ) :=
  -I * expect ρ (heisC H t A * B - B * heisC H t A)

def moment (H ρ A : Mat d) (n : ℕ) := expect ρ (A * H ^ n * A)

lemma heis_zero (H A : Mat d) : heisC H 0 A = A := by simp [heisC]

theorem retarded_agrees (H ρ A : Mat d) {t : ℝ} (ht : 0 ≤ t) :
    retardedSusceptibility H ρ A A t = signal H ρ A A t := by
  rcases ht.eq_or_lt with rfl | h
  · simp [retardedSusceptibility, signal, heis_zero, expect]
  simp [retardedSusceptibility, h, signal, Ring.lie_def]

lemma derivative (H A : Mat d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => heisC H s A) (heisC H t (step H A)) t := by
  have he (s : ℝ) (c : ℂ) : s • (c • H) = (c * s) • H := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
    exact congrArg (· • H) (mul_comm (s : ℂ) c)
  have hl := hasDerivAt_exp_smul_const (I • H) t
  have hr := hasDerivAt_exp_smul_const' ((-I) • H) t
  simp only [he, neg_mul] at hl hr
  refine ((hl.mul_const A).mul hr).congr_deriv ?_
  simp only [heisC, step, Matrix.mul_smul, Matrix.smul_mul, neg_smul, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.sub_mul, Matrix.mul_sub, smul_sub, Matrix.mul_assoc]
  rw [sub_eq_add_neg]

lemma iterate (H A : Mat d) (L : Mat d →ₗ[ℂ] ℂ) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => L (heisC H t A)) 0 = L ((step H)^[n] A) := by
  induction n generalizing A with
  | zero => simp [heis_zero]
  | succ n ih =>
    have hd : deriv (fun t : ℝ => L (heisC H t A)) =
        fun t : ℝ => L (heisC H t (step H A)) := by
      funext t
      exact ((L.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
        (derivative H A t)).deriv
    rw [iteratedDeriv_succ', hd, ih, Function.iterate_succ_apply]

def mean (ρ : Mat d) : Mat d →ₗ[ℂ] ℂ :=
  (Matrix.traceLinearMap d ℂ ℂ).comp (LinearMap.mulLeft ℂ ρ)

theorem expectation_derivative (H ρ A : Mat d) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => expect ρ (heisC H t A)) 0 =
      expect ρ ((step H)^[n] A) := iterate H A (mean ρ) n

theorem signal_derivative (H ρ A B : Mat d) (n : ℕ) :
    iteratedDeriv n (signal H ρ A B) 0 =
      -I * expect ρ ((step H)^[n] A * B - B * (step H)^[n] A) :=
  iterate H A ((-I) • (mean ρ).comp (LinearMap.mulRight ℂ B - LinearMap.mulLeft ℂ B)) n

variable {H ρ : Mat d}

lemma left (h : ρ * H = 0) (A : Mat d) (n : ℕ) :
    ρ * (step H)^[n] A = (-I) ^ n • (ρ * A * H ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', step, Matrix.mul_smul, Matrix.mul_sub,
      ← Matrix.mul_assoc, h, Matrix.zero_mul, zero_sub, ← Matrix.mul_assoc, ih,
      Matrix.smul_mul, smul_neg, smul_smul, pow_succ' (-I), neg_mul, neg_smul, pow_succ,
      Matrix.mul_assoc (ρ * A)]

lemma right (h : H * ρ = 0) (A : Mat d) (n : ℕ) :
    (step H)^[n] A * ρ = I ^ n • (H ^ n * A * ρ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', step, Matrix.smul_mul, Matrix.sub_mul,
      Matrix.mul_assoc, Matrix.mul_assoc _ H, h, Matrix.mul_zero, sub_zero, ih,
      Matrix.mul_smul, smul_smul, pow_succ' I, pow_succ' H]
    simp only [Matrix.mul_assoc]

theorem moment_derivative (hl : ρ * H = 0) (hr : H * ρ = 0) (A : Mat d) (n : ℕ) :
    iteratedDeriv n (signal H ρ A A) 0 = -I * ((-I) ^ n - I ^ n) * moment H ρ A n := by
  rw [signal_derivative, moment, expect, expect, Matrix.mul_sub, trace_sub,
    ← Matrix.mul_assoc, left hl, Matrix.smul_mul, trace_smul,
    trace_mul_comm ρ, Matrix.mul_assoc A, right hr, Matrix.mul_smul, trace_smul,
    ← Matrix.mul_assoc A, trace_mul_comm _ ρ]
  simp only [smul_eq_mul, Matrix.mul_assoc]
  ring

theorem even_derivative (hl : ρ * H = 0) (hr : H * ρ = 0) (A : Mat d) (m : ℕ) :
    iteratedDeriv (2 * m) (signal H ρ A A) 0 = 0 := by
  rw [moment_derivative hl hr, pow_mul, pow_mul, neg_sq, sub_self, mul_zero, zero_mul]

theorem odd_derivative (hl : ρ * H = 0) (hr : H * ρ = 0) (A : Mat d) (m : ℕ) :
    iteratedDeriv (2 * m + 1) (signal H ρ A A) 0 =
      -2 * (-1) ^ m * moment H ρ A (2 * m + 1) := by
  rw [moment_derivative hl hr, pow_succ, pow_succ I, pow_mul, pow_mul, neg_sq, I_sq]
  have h := I_sq
  linear_combination 2 * (-1 : ℂ) ^ m * moment H ρ A (2 * m + 1) * h

end

end QM.Finite.Spectroscopy
