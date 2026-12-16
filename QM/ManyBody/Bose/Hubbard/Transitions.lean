/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.ManyBody.Bose.Hubbard.Fluctuations

/-!
# Small depletion controls the local transition equations

## Main results

* `Data.recurrence` controls neighbouring occupation coefficients.
* `Data.exchange` bounds the two hopping terms that cancel in the coherent limit.
-/

noncomputable section

namespace QM.ManyBody.Bose.Hubbard

open Matrix Filter Topology Real
open scoped ComplexOrder

variable {ι : Type} [Fintype ι]

/-- Scaled partial isometries, including the first two vacuum transitions. -/
def Transition (B : Op ι) := ∃ c : ℝ, B * Bᴴ * B = c • B ∧ c ≤ 4

variable {s : State ι} {A F B : Op ι} {ρ z f : ℝ}

lemma Transition.star (h : Transition B) : Transition Bᴴ := by
  obtain ⟨c, he, hc⟩ := h
  refine ⟨c, ?_, hc⟩
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_smul,
    star_trivial, Matrix.mul_assoc] using congrArg Matrix.conjTranspose he

lemma Transition.bound (h : Transition B) (s : State ι) (X : Op ι) :
    s.size (B * X) ≤ 2 * s.size X := by
  obtain ⟨_, he, hc⟩ := h
  exact s.size_square he hc X

lemma Transition.size (h : Transition B) (s : State ι) : s.size B ≤ 2 := by
  classical
  simpa using h.bound s 1

lemma Transition.mean (h : Transition B) (s : State ι) : |s.mean B| ≤ 2 := by
  classical
  have hh := s.cs 1 B
  rw [State.size_one, one_mul, State.pair, conjTranspose_one, Matrix.one_mul] at hh
  exact hh.trans (h.size s)

variable [DecidableEq ι]

/-- A is the site annihilator. F is the sum of neighbouring annihilators plus the source. -/
structure Data (s : State ι) (A F : Op ι) (ρ z f : ℝ) : Prop where
  density : s.pair A A = ρ
  amplitude : s.mean A = z
  low : ρ < 1
  field : |f| ≤ 7
  spread : s.size (F - f • 1) ≤ 6 * √(ρ - z ^ 2)

namespace Data

variable (h : Data s A F ρ z f)
include h

lemma amplitude_sq : z ^ 2 ≤ ρ := by
  have hh := s.cs 1 A
  rw [State.size_one, one_mul, State.pair, conjTranspose_one, Matrix.one_mul, h.amplitude] at hh
  have := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rwa [sq_abs, State.size_sq, h.density] at this

lemma amplitude_le : |z| ≤ 1 := by nlinarith [sq_abs z, h.amplitude_sq, h.low]

lemma small : √(ρ - z ^ 2) ≤ 1 := sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith [h.low]⟩

lemma size_le : s.size A ≤ 1 := by
  rw [State.size, h.density]
  exact sqrt_le_iff.mpr ⟨zero_le_one, by linarith [h.low]⟩

lemma recurrence (hb : Transition B) :
    |s.mean (B * A) - z * s.mean B| ≤ 2 * √(ρ - z ^ 2) := by
  have hh := s.cs Bᴴ (A - z • 1)
  rw [s.pair_sub, State.pair, State.pair, conjTranspose_conjTranspose, Matrix.mul_one,
    s.fluctuation h.amplitude, h.density] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (hb.star.size s) (sqrt_nonneg _))

lemma neighbour (hb : Transition B) :
    |s.mean (B * F) - f * s.mean B| ≤ 12 * √(ρ - z ^ 2) := by
  have hh := s.cs Bᴴ (F - f • 1)
  rw [s.pair_sub, State.pair, State.pair, conjTranspose_conjTranspose, Matrix.mul_one] at hh
  exact hh.trans ((mul_le_mul (hb.star.size s) h.spread (s.size_nonneg _) (by norm_num)).trans_eq
    (by ring))

private lemma left (hb : Transition B) :
    |s.pair F (B * A) - f * s.mean (B * A)| ≤ 12 * √(ρ - z ^ 2) := by
  have hh := s.cs (B * A) (F - f • 1)
  rw [s.pair_sub, s.symm _ F, s.symm _ 1, show s.pair 1 (B * A) = s.mean (B * A)
    by simp [State.pair]] at hh
  have hu : s.size (B * A) ≤ 2 := by linarith [hb.bound s A, h.size_le]
  exact hh.trans ((mul_le_mul hu h.spread (s.size_nonneg _) (by norm_num)).trans_eq (by ring))

theorem exchange (hb : Transition B) :
    |s.pair F (B * A) - s.pair A (B * F)| ≤ 52 * √(ρ - z ^ 2) := by
  have h₁ := h.left hb
  have h₂ := h.left hb.star
  rw [State.pair, ← s.mean_star (Fᴴ * _), conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← State.pair] at h₂
  have h₃ : |f * (s.mean (B * A) - z * s.mean B)| ≤ 14 * √(ρ - z ^ 2) := by
    rw [abs_mul]
    exact (mul_le_mul h.field (h.recurrence hb) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have h₄ : |f * (s.mean (Bᴴ * A) - z * s.mean B)| ≤ 14 * √(ρ - z ^ 2) := by
    have hh := h.recurrence hb.star
    rw [s.mean_star B] at hh
    rw [abs_mul]
    exact (mul_le_mul h.field hh (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  simp only [abs_le] at *
  constructor <;> linarith

end Data

end QM.ManyBody.Bose.Hubbard
