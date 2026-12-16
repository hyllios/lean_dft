/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Topology.Pump.Leg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The rotating two-level system

The Bloch polar angle moves at speed twice ε. The excited component
contains a fast transient already at first order in the speed.

## Main results

* `amp_norm` gives the return and transition probabilities.
* `first_order` controls the correction uniformly for a full leg.
-/

namespace QM.Finite.Pump

noncomputable section
open Real ComplexConjugate

def freq (ε : ℝ) := √(1 + ε^2)
def osc (ε t : ℝ) := sin (freq ε * t) / freq ε
def amp (ε t : ℝ) : ℂ := ↑(cos (freq ε * t)) + ↑(osc ε t) * Complex.I
def mix (ε t : ℝ) := ε * osc ε t
def duration (ε : ℝ) := π / (2 * ε)

theorem freq_sq (ε : ℝ) : freq ε ^ 2 = 1 + ε^2 := sq_sqrt (by positivity)

theorem freq_ge (ε : ℝ) : 1 ≤ freq ε := by
  unfold freq
  exact one_le_sqrt.mpr (by linarith [sq_nonneg ε])

theorem freq_pos (ε : ℝ) : 0 < freq ε := lt_of_lt_of_le zero_lt_one (freq_ge ε)

theorem amp_norm (ε t : ℝ) : Complex.normSq (amp ε t) + mix ε t ^ 2 = 1 := by
  have he : osc ε t * freq ε = sin (freq ε * t) :=
    div_mul_cancel₀ _ (freq_pos ε).ne'
  simp only [amp, mix, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im, neg_zero,
    add_zero, zero_add]
  have h := cos_sq_add_sin_sq (freq ε * t)
  rw [← he, mul_pow, freq_sq] at h
  linarith

theorem mix_bound {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) : |mix ε t| ≤ ε := by
  have h : |osc ε t| ≤ 1 := by
    rw [osc, abs_div, abs_of_pos (freq_pos ε), div_le_iff₀ (freq_pos ε), one_mul]
    exact (abs_sin_le_one _).trans (freq_ge ε)
  rw [mix, abs_mul, abs_of_nonneg hε]
  exact mul_le_of_le_one_right hε h

/-- Uniform estimate including the oscillatory correction from the initial condition. -/
theorem first_order {ε t : ℝ} (he : 0 < ε) (ht : 0 ≤ t) (hend : 2 * ε * t ≤ π) :
    |-mix ε t - -(ε * sin t)| ≤ ε^3 / 2 + π * ε^2 / 4 := by
  have hg := freq_ge ε
  have hr : freq ε - 1 ≤ ε^2 / 2 := by nlinarith [freq_sq ε, sq_nonneg (freq ε - 1)]
  have ho : |osc ε t| ≤ 1 := by
    rw [osc, abs_div, abs_of_pos (freq_pos ε), div_le_iff₀ (freq_pos ε), one_mul]
    exact (abs_sin_le_one _).trans hg
  have h₁ : |osc ε t - sin (freq ε * t)| ≤ ε^2 / 2 := by
    have h : osc ε t - sin (freq ε * t) = osc ε t * (1 - freq ε) := by
      rw [mul_sub, mul_one, show osc ε t * freq ε = _ from
        div_mul_cancel₀ (sin (freq ε * t)) (freq_pos ε).ne']
    rw [h, abs_mul, abs_of_nonpos (by linarith : 1 - freq ε ≤ 0)]
    nlinarith
  have h₂ := abs_sin_sub_sin_le (freq ε * t) t
  rw [abs_of_nonneg (by nlinarith : 0 ≤ freq ε * t - t)] at h₂
  rw [neg_sub_neg, abs_sub_comm, mix, ← mul_sub, abs_mul, abs_of_pos he]
  calc
    _ ≤ ε * (ε^2 / 2 + (freq ε * t - t)) := by
      exact mul_le_mul_of_nonneg_left
        ((abs_sub_le _ (sin (freq ε * t)) _).trans (add_le_add h₁ h₂)) he.le
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr ht) he.le
      linarith [mul_le_mul_of_nonneg_right hend (sq_nonneg ε)]

end

end QM.Finite.Pump
