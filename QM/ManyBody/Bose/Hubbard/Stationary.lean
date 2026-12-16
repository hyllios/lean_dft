/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Eliminating the chemical potential between two local transitions

## Main results

* `Moments.obstruction` bounds the product of the two transition means.
* `Moments.lower` gives a positive depletion floor below unit filling.
-/

noncomputable section

namespace QM.ManyBody.Bose.Hubbard

open Real

/-- Real matrix elements of the vacuum projection and its first two lowering
transitions. The second transition is scaled by the square root of two. -/
structure Moments (ρ z U μ f p b c : ℝ) : Prop where
  low : ρ < 1
  amp : |z| ≤ 1
  sq : z ^ 2 ≤ ρ
  field : |f| ≤ 7
  empty : 1 - ρ ≤ p
  hp : |p| ≤ 2
  hb : |b| ≤ 2
  hc : |c| ≤ 2
  first : |b - z * p| ≤ 2 * √(ρ - z ^ 2)
  second : |c - z * b| ≤ 2 * √(ρ - z ^ 2)
  one : |(-μ) * b - f * p| ≤ 64 * √(ρ - z ^ 2)
  two : |(U - 2 * μ) * c - 2 * f * b| ≤ 76 * √(ρ - z ^ 2)

/-- A conservative lower bound uniform in source, chemical potential and cutoff. -/
def floorBound (U ρ : ℝ) :=
  (min (ρ * (1 - ρ) / 16) (U * (ρ * (1 - ρ)) ^ 2 / 8320)) ^ 2

variable {ρ z U μ f p b c : ℝ}

lemma floor_pos (hu : 0 < U) (hr : 0 < ρ) (hl : ρ < 1) : 0 < floorBound U ρ := by
  have := sub_pos.mpr hl
  unfold floorBound
  positivity

namespace Moments

variable (h : Moments ρ z U μ f p b c)
include h

theorem obstruction : |U * b * c| ≤ 520 * √(ρ - z ^ 2) := by
  let r := √(ρ - z ^ 2)
  have bd {x y a k : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ k * r) : |x * y| ≤ a * k * r := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have h₁ := bd h.hc h.one
  have h₂ := bd h.hb h.two
  have h₃ := bd h.field (bd h.hb h.first)
  have h₄ := bd h.field (bd h.hp h.second)
  change |U * b * c| ≤ 520 * r
  have hr : 0 ≤ r := sqrt_nonneg _
  simp only [abs_le] at *
  constructor <;> linarith

theorem lower (hu : 0 < U) (hr : 0 < ρ) : floorBound U ρ ≤ ρ - z ^ 2 := by
  let r := √(ρ - z ^ 2)
  let a := ρ * (1 - ρ)
  have ha : 0 < a := mul_pos hr (sub_pos.mpr h.low)
  have hs : r ^ 2 = ρ - z ^ 2 := sq_sqrt (sub_nonneg.mpr h.sq)
  have hp : 0 ≤ p := (sub_pos.mpr h.low).le.trans h.empty
  have hmin : min (a / 16) (U * a ^ 2 / 8320) ≤ r := by
    rcases le_or_gt (a / 16) r with hh | hh
    · exact (min_le_left _ _).trans hh
    refine (min_le_right _ _).trans ?_
    have hr' : r ≤ 1 := by nlinarith [h.low]
    have hz : |z * (b - z * p)| ≤ 2 * r := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) h.amp).trans h.first
    have hc' : a / 4 ≤ c := by
      have hh' : a ≤ ρ * p := mul_le_mul_of_nonneg_left h.empty hr.le
      have ht : r ^ 2 * p ≤ 2 * r := by
        have hpp := (abs_le.mp h.hp).2
        nlinarith [mul_le_mul_of_nonneg_left hpp (sq_nonneg r), show 0 ≤ r from sqrt_nonneg _]
      have hsecond : |c - z * b| ≤ 2 * r := h.second
      nlinarith [(abs_le.mp hz).1, (abs_le.mp hsecond).1,
        congrArg (fun x ↦ x * p) hs]
    have hb' : a / 4 ≤ |b| := by
      have hbz : z * b ≤ |b| := (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) h.amp)
      have hh' : a ≤ ρ * p := mul_le_mul_of_nonneg_left h.empty hr.le
      have hpp := (abs_le.mp h.hp).2
      nlinarith [(abs_le.mp hz).1, congrArg (fun x ↦ x * p) hs,
        mul_le_mul_of_nonneg_left hpp (sq_nonneg r), show 0 ≤ r from sqrt_nonneg _]
    have he : |U * b * c| ≤ 520 * r := h.obstruction
    rw [abs_mul, abs_mul, abs_of_pos hu, abs_of_pos (by linarith : 0 < c)] at he
    have := mul_le_mul (mul_le_mul_of_nonneg_left hb' hu.le) hc' (by positivity)
      (by positivity)
    linarith
  exact (pow_le_pow_left₀ (by positivity) hmin 2).trans_eq hs

end Moments

end QM.ManyBody.Bose.Hubbard
