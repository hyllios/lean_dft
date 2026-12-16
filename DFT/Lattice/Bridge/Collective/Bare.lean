/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Collective.Pin
import DFT.Lattice.Bridge.Collective.Gibbs

/-!
# The unperturbed number penalty

The Boltzmann matrix is a scalar on the complement of the
selected number vector. The collective field is off-diagonal,
so its expectation vanishes.

## Main results

* `bare_weights` splits the exponential into the pinned line and an identity term.
* `bare_partition` evaluates its trace.
* `bare_response` shows that the normalized order parameter vanishes.
-/

namespace DFT.Lattice.Bridge.Collective

noncomputable section
open Matrix QM.ManyBody Finset HardCore

variable {L : ℕ}
open Real QM.Finite
open scoped Matrix.Norms.L2Operator ComplexOrder

def tailWeight (L : ℕ) (β : ℝ) := exp (-β * L)
def magnet (m : Level L) (β h : ℝ) :=
  (gibbs (model m h) β * B L).trace.re / 2

variable (m : Level L) (β : ℝ)

theorem bare_weights :
    boltzmann (model m 0) β =
      (1-(tailWeight L β : ℂ)) • pin m + (tailWeight L β : ℂ) • (1 : Small L) := by
  have he : model m 0 = diagonal fun i => if i = m then (0 : ℂ) else L := by
    simp only [model,Complex.ofReal_zero,zero_smul,sub_zero,penalty,pin]
    rw [← diagonal_one,diagonal_sub,← diagonal_smul]
    congr 1
    ext i
    by_cases h : i = m <;> simp [h]
  rw [boltzmann_eq_exp (model_herm m 0),he,← diagonal_smul,Matrix.exp_diagonal,
    pin,← diagonal_one,← diagonal_smul,← diagonal_smul,diagonal_add]
  congr 1
  funext i
  by_cases h : i = m <;>
    simp [h,← Complex.exp_eq_exp_ℂ,tailWeight,Complex.ofReal_exp]

lemma trace_pin : (pin m).trace = 1 := by simp [pin]

theorem bare_partition :
    partitionFn (model m 0) β = 1 + L * tailWeight L β := by
  rw [partitionFn,bare_weights,trace_add,trace_smul,trace_smul,trace_pin,trace_one]
  simp [Level,Complex.mul_re]
  ring

theorem bare_response : magnet m β 0 = 0 := by
  have he : (pin m * B L).trace = 0 := by
    simp [pin,trace,diagonal_mul,zero_diag]
  have ht : (B L).trace = 0 := by simp [trace,zero_diag]
  rw [magnet,gibbs,bare_weights,Matrix.smul_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.one_mul,trace_smul,trace_add,trace_smul,trace_smul,he,ht]
  simp

lemma bare_nonpos (hb : 0 < β) : freeEnergy (model m 0) β ≤ 0 := by
  rw [freeEnergy,bare_partition]
  apply mul_nonpos_of_nonpos_of_nonneg (by simp [hb.le])
  exact log_nonneg (le_add_of_nonneg_right (by unfold tailWeight; positivity))

end

end DFT.Lattice.Bridge.Collective
