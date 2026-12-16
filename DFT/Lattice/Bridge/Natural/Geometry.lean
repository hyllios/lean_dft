/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Natural.Singlet

/-!
# Geometry of the singlet search

The even doublon weight is bounded below by the smaller
root of a quadratic. Purity and zero current make the
covalent and odd amplitudes collinear in the complex plane.

## Main results

* `State.disk` bounds the admissible one-body data.
* `State.pure_bound` bounds the interaction of every complex singlet.
-/

namespace DFT.Lattice.Bridge.Natural

noncomputable section
open Real Matrix
open scoped ComplexConjugate

def low (x z : ℝ) := (1-√(1-R x z))/2

def pureCost (x z : ℝ) := (z^2+x^2*low x z)/R x z

lemma R_pos (x z : ℝ) : 0 ≤ R x z := by unfold R; positivity

variable {x z : ℝ}

lemma root_identity (hr : R x z ≤ 1) :
    4*low x z*(1-low x z) = R x z := by
  unfold low
  linarith [sq_sqrt (sub_nonneg.mpr hr)]

lemma root_half (x z : ℝ) : low x z ≤ 1/2 := by
  unfold low
  linarith [sqrt_nonneg (1-R x z)]

lemma positive_root (hp : 0 < R x z) (hr : R x z ≤ 1) : 0 < low x z := by
  have he := root_identity hr
  nlinarith [sq_nonneg (low x z)]

lemma lower_root {p : ℝ} (he : R x z ≤ 4 * p * (1 - p)) : low x z ≤ p := by
  have hh : 1-2*p ≤ √(1-R x z) :=
    le_sqrt_of_sq_le (by linarith)
  unfold low
  linarith

lemma inner_bound (a b : ℂ) : innerR a b ^ 2 ≤ ‖a‖^2 * ‖b‖^2 := by
  have he := Complex.sq_norm_sub_sq_re (conj a*b)
  rw [norm_mul,Complex.norm_conj,mul_pow] at he
  unfold innerR
  linarith [sq_nonneg (conj a*b).im]

namespace State

variable {s : State}

lemma X_bound (s : State) : s.X^2 ≤ 4*s.P*s.V := by
  unfold X P V
  linarith [inner_bound s.u s.v]

lemma Z_bound (s : State) : s.Z^2 ≤ 4*s.P*s.W := by
  unfold Z P W
  linarith [inner_bound s.u s.w]

lemma cap (hs : s.unit) : R s.X s.Z ≤ 4*s.P*(1-s.P) := by
  unfold unit mass at hs
  unfold R
  linear_combination X_bound s + Z_bound s + 4*s.P*hs

theorem disk (hs : s.unit) : R s.X s.Z ≤ 1 := by
  nlinarith [cap hs,sq_nonneg (1-2*s.P)]

lemma collinear (hy : s.Y = 0) : (s.Z : ℂ)*s.v = (s.X : ℂ)*s.w := by
  simp only [Y,Complex.mul_im,Complex.conj_re,Complex.conj_im] at hy
  apply Complex.ext <;> simp [X,Z,innerR,Complex.mul_re,Complex.mul_im]
  · linear_combination s.u.im * hy
  · linear_combination -s.u.re * hy

theorem pure_identity (hs : s.unit) (hy : s.Y = 0) :
    R s.X s.Z * s.cost = s.Z^2 + s.X^2*s.P := by
  have he := congrArg (fun w : ℂ => ‖w‖^2) (collinear hy)
  simp only [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] at he
  change s.Z^2*s.V = s.X^2*s.W at he
  unfold unit mass at hs
  unfold R cost
  linear_combination s.Z^2 * hs - he

theorem pure_bound (hs : s.fits x z) : pureCost x z ≤ s.cost := by
  obtain ⟨hu,rfl,hy,rfl⟩ := hs
  unfold pureCost
  rcases (R_pos s.X s.Z).eq_or_lt with he|he
  · rw [← he,div_zero]
    unfold cost P W
    positivity
  rw [div_le_iff₀ he,mul_comm s.cost,pure_identity hu hy]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (lower_root (cap hu)) (sq_nonneg _)) _

end State

end

end DFT.Lattice.Bridge.Natural
