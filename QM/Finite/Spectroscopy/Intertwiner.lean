/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Spectroscopy.Moments

/-!
# Intertwiners invisible to linear probes

## Main results

* `stationary_signal` reduces the causal commutator to two transfer amplitudes.
* `same_response` transfers all times at once, requiring intertwining
  only between the two probes.
-/

namespace QM.Finite.Spectroscopy

open Matrix Complex
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {d : Type*} [Fintype d] [DecidableEq d]
variable {H K ρ U : Mat d}

lemma transfer_exp (h : U * H = K * U) (z : ℂ) :
    U * NormedSpace.exp (z • H) = NormedSpace.exp (z • K) * U := by
  have hh : SemiconjBy U (z • H) (z • K) := by
    rw [SemiconjBy, Matrix.mul_smul, Matrix.smul_mul, h]
  let : NormedAlgebra ℚ (Mat d) := NormedAlgebra.restrictScalars ℚ ℂ _
  exact hh.exp_right

def amplitude (H ρ A B : Mat d) (z : ℂ) :=
  expect ρ (A * NormedSpace.exp (z • H) * B)

theorem stationary_signal (hl : ρ * H = 0) (hr : H * ρ = 0) (A B : Mat d) (t : ℝ) :
    signal H ρ A B t = -I *
      (amplitude H ρ A B (-(I * t)) - amplitude H ρ B A (I * t)) := by
  have l (z : ℂ) : ρ * NormedSpace.exp (z • H) = ρ := by
    simpa using transfer_exp (show ρ * H = (0 : Mat d) * ρ by rw [hl, Matrix.zero_mul]) z
  have r (z : ℂ) : NormedSpace.exp (z • H) * ρ = ρ := by
    simpa using (transfer_exp (show ρ * (0 : Mat d) = H * ρ by rw [hr, Matrix.mul_zero]) z).symm
  unfold signal amplitude expect heisC
  rw [Matrix.mul_sub, trace_sub]
  refine congrArg (fun c : ℂ => -I * c) (congrArg₂ (· - ·) ?_ ?_)
  · simp only [← Matrix.mul_assoc, l]
  · rw [trace_mul_comm ρ, trace_mul_comm ρ]
    simp only [Matrix.mul_assoc, r]

lemma amplitude_eq (h : U * H = K * U) {A B : Mat d}
    (ha : ρ * A * U = ρ * A) (hb : U * (B * ρ) = B * ρ) (z : ℂ) :
    amplitude H ρ A B z = amplitude K ρ A B z := by
  unfold amplitude expect
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← ha, Matrix.mul_assoc (ρ * A),
    transfer_exp h, Matrix.mul_assoc (ρ * A), Matrix.mul_assoc _ U]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm ρ, trace_mul_comm ρ]
  simp only [Matrix.mul_assoc, hb]

/-- An intertwiner need not be invertible. It suffices to leave the prepared
probe vectors and covectors unchanged. -/
theorem same_response (hl : ρ * H = 0) (hr : H * ρ = 0)
    (kl : ρ * K = 0) (kr : K * ρ = 0) (h : U * H = K * U)
    {A B : Mat d} (ha : ρ * A * U = ρ * A) (ha' : U * (A * ρ) = A * ρ)
    (hb : ρ * B * U = ρ * B) (hb' : U * (B * ρ) = B * ρ) (t : ℝ) :
    retardedSusceptibility H ρ A B t = retardedSusceptibility K ρ A B t := by
  by_cases ht : 0 < t
  · rw [retardedSusceptibility, retardedSusceptibility, ite_eq_left ht, ite_eq_left ht]
    change signal H ρ A B t = signal K ρ A B t
    rw [stationary_signal hl hr, stationary_signal kl kr,
      amplitude_eq h ha hb', amplitude_eq h hb ha']
  simp [retardedSusceptibility, ht]

end

end QM.Finite.Spectroscopy
