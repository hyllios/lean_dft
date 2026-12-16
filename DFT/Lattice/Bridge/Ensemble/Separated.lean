/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Ensemble.Search

/-!
# Separated singlet fragments

The three diagonal populations lie between the smallest and largest
weights. In this basis only the two end configurations carry interaction
energy and their difference is the density imbalance.

## Main results

* `Dimer.bounds` sandwiches each population between the extreme weights.
* `Dimer.atomic_lower` gives the sharp piecewise-linear lower bound.
-/

namespace DFT.Lattice.Bridge.Ensemble
namespace Dimer

noncomputable section
open Real Matrix QM.Finite QM.Finite.Ensemble DFT.Lattice.Bridge.HubbardDimer.Response

def atomic (U : ℝ) : Mat := diagonal ![(U : ℂ), 0, U]
def pop (w : Weights 3) (φ : Frame) (j : Fin 3) := (state w φ j j).re

theorem pop_sum (w : Weights 3) (φ : Frame) :
    pop w φ 0 + pop w φ 1 + pop w φ 2 = 1 := by
  have h := congrArg Complex.re (is_state w φ).2
  simpa [pop, trace, Fin.sum_univ_three] using h

theorem pop_eq (w : Weights 3) (φ : Frame) (j : Fin 3) :
    pop w φ j = ∑ i, w.w i * Complex.normSq (φ i j) := by
  simp [pop, state, Matrix.sum_apply, proj, vecMulVec_apply, Complex.re_sum,
    Complex.mul_conj]

theorem observe (U : ℝ) (w : Weights 3) (φ : Frame) :
    energy bias w φ = pop w φ 0 - pop w φ 2 ∧
    energy (atomic U) w φ = U * (pop w φ 0 + pop w φ 2) := by
  constructor <;> simp [pop, energy, atomic, bias, trace, Fin.sum_univ_three] <;> ring

variable {p q U x : ℝ}

theorem bounds (h : Allowed p q) (φ : Frame) (j : Fin 3) :
    q ≤ pop (weights h) φ j ∧ pop (weights h) φ j ≤ 1 - p - q := by
  have he : ∑ i, Complex.normSq (φ i j) = 1 := by
    have hh := congrArg (fun M : Mat => (M j j).re) (sum_proj_eq_one φ)
    simpa [Matrix.sum_apply, proj, vecMulVec_apply, Complex.re_sum, Complex.mul_conj] using hh
  rw [pop_eq]
  constructor
  · calc
      _ = ∑ i, q * Complex.normSq (φ i j) := by rw [← Finset.mul_sum, he, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right ((weights h).ordered (show i ≤ 2 by omega))
          (Complex.normSq_nonneg _)
  · calc
      _ ≤ ∑ i, (1-p-q) * Complex.normSq (φ i j) := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right ((weights h).ordered (show 0 ≤ i by omega))
          (Complex.normSq_nonneg _)
      _ = _ := by rw [← Finset.mul_sum, he, mul_one]

def atomicValue (U p q x : ℝ) := U * max (p+q) (|x|+2*q)

theorem atomic_lower (hU : 0 ≤ U) (h : Allowed p q) (φ : Frame)
    (hx : energy bias (weights h) φ = x) :
    |x| ≤ capacity p q ∧ atomicValue U p q x ≤ energy (atomic U) (weights h) φ := by
  obtain ⟨hl,he⟩ := observe U (weights h) φ
  rw [hl] at hx
  rw [he, atomicValue]
  have h₀ := bounds h φ 0
  have h₁ := bounds h φ 1
  have h₂ := bounds h φ 2
  have hs := pop_sum (weights h) φ
  constructor
  · rw [abs_le, capacity]; constructor <;> linarith
  apply mul_le_mul_of_nonneg_left _ hU
  rw [max_le_iff]
  constructor
  · linarith
  · rcases le_total 0 x with hp|hn
    · rw [abs_of_nonneg hp]; linarith
    · rw [abs_of_nonpos hn]; linarith

end
end Dimer

end DFT.Lattice.Bridge.Ensemble
