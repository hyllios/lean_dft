/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Collective.Normalized

/-!
# An extensive energy penalty for changing pair number

Give one collective number state energy zero and all others
energy L. A pair source has zero diagonal on the chosen line.
Completing two squares controls its effect uniformly in size.

## Main results

* `cost` bounds the field-induced lowering of the energy.
-/

namespace DFT.Lattice.Bridge.Collective

noncomputable section
open Matrix QM.ManyBody Finset HardCore

variable {L : ℕ}
open scoped ComplexOrder

def pin (m : Level L) : Small L := diagonal fun i => if i = m then 1 else 0
def penalty (m : Level L) := 1 - pin m
def model (m : Level L) (h : ℝ) := (L : ℂ) • (penalty m - (h : ℂ) • B L)

variable (m : Level L)

lemma pin_herm : (pin m)ᴴ = pin m := by
  ext i j
  simp [pin,diagonal,eq_comm]
  split_ifs <;> simp_all

lemma pin_sq : pin m * pin m = pin m := by
  rw [pin,diagonal_mul_diagonal]
  congr 1
  funext i
  split <;> simp

lemma pin_pos : (pin m).PosSemidef := by
  apply PosSemidef.diagonal
  intro i
  change 0 ≤ (if i = m then (1 : ℂ) else 0)
  split <;> simp

lemma penalty_pos : (penalty m).PosSemidef := by
  have he := posSemidef_conjTranspose_mul_self (penalty m)
  simpa only [penalty,conjTranspose_sub,conjTranspose_one,pin_herm,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_sub,Matrix.mul_one,pin_sq,sub_self,sub_zero] using he

lemma compress : pin m * B L * pin m = 0 := by
  ext i j
  rw [pin,Matrix.mul_diagonal,diagonal_mul,Matrix.zero_apply]
  by_cases hi : i = m <;> by_cases hj : j = m <;> simp [hi,hj,zero_diag]

lemma model_herm (h : ℝ) : (model m h).IsHermitian := by
  simp [model,IsHermitian,penalty,pin_herm,B_herm]

private lemma compressed_bound : ((1 : Small L) - (B L * pin m)ᴴ * (B L * pin m)).PosSemidef := by
  have he := (penalty_pos m).add ((contraction L).conjTranspose_mul_mul_same (pin m))
  rw [penalty,pin_herm,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,pin_sq] at he
  rw [conjTranspose_mul,pin_herm,B_herm]
  simp only [Matrix.mul_assoc] at he ⊢
  convert he using 1
  abel

private def square (m : Level L) (A : Small L) (h : ℝ) :=
  (penalty m - (h : ℂ) • A)ᴴ * (penalty m - (h : ℂ) • A) +
    ((h : ℂ)^2) • (1 - Aᴴ * A)

private lemma square_pos (A : Small L) (h : ℝ) (ha : (1 - Aᴴ * A).PosSemidef) :
    (square m A h).PosSemidef := by
  refine (posSemidef_conjTranspose_mul_self _).add (ha.smul ?_)
  rw [← Complex.ofReal_pow,Complex.zero_le_real]
  positivity

private lemma expand (A : Small L) (h : ℝ) :
    square m A h = penalty m - (h : ℂ) • (penalty m * A + Aᴴ * penalty m) +
      (h : ℂ)^2 • (1 : Small L) := by
  have he : penalty m * penalty m = penalty m := by
    rw [penalty,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,pin_sq,
      sub_self,sub_zero]
  have hh := (penalty_pos m).isHermitian.eq
  simp only [square,conjTranspose_sub,conjTranspose_smul,hh,Complex.star_def,Complex.conj_ofReal,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,he]
  module

theorem cost (h : ℝ) :
    (model m h + ((L : ℂ)*(h : ℂ)^2) • (1 : Small L)).PosSemidef := by
  have he : penalty m * B L + (B L)ᴴ * penalty m +
      (penalty m * (B L * pin m) + (B L * pin m)ᴴ * penalty m) = (2 : ℂ) • B L := by
    simp only [penalty,conjTranspose_mul,pin_herm,B_herm,Matrix.sub_mul,Matrix.mul_sub,
      Matrix.one_mul,Matrix.mul_one,← Matrix.mul_assoc,compress]
    module
  have hh := (square_pos m (B L) h (by rw [B_herm]; exact contraction L)).add
    (square_pos m (B L * pin m) h (compressed_bound m))
  have hk : (0 : ℂ) ≤ (L : ℂ)/2 := by
    rw [show (L : ℂ)/2 = (((L : ℝ)/2 : ℝ) : ℂ) by simp,Complex.zero_le_real]
    positivity
  convert hh.smul hk using 1
  rw [expand,expand,model]
  have he' := congrArg (fun A => ((L : ℂ)/2 * (h : ℂ)) • A) he
  linear_combination (norm := module) he'

end

end DFT.Lattice.Bridge.Collective
