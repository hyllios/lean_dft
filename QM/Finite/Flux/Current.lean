/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Flux.Ground

/-!
# The branch derivative and the physical bond current

Normalize the Fourier characters in the counting measure.
The current into the next site is uniform and equals minus
the derivative with respect to the total flux.

## Main results

* `orbital` is a normalized eigenstate.
* `physical` and `derivative` give the two evaluations of the current.
-/

namespace QM.Finite.Flux

noncomputable section
open Matrix Real
open scoped ComplexConjugate

namespace Uniform

variable {L : ℕ} [NeZero L] {Φ t : ℝ}

def plane (L : ℕ) [NeZero L] (m : ℤ) (x : ZMod L) :=
  Complex.ofReal (√(1 / (L : ℝ))) * mode (m : ZMod L) x

def physicalCurrent (t Φ : ℝ) (u : ZMod L → ℂ) (x : ZMod L) :=
  2 * (conj (u (x + 1)) * (-(t : ℂ) * phase L Φ) * u x).im

def current (L : ℕ) (t : ℝ) (m : ℤ) (Φ : ℝ) :=
  -2 * t * sin ((Φ - 2 * π * m) / L) / L

lemma density (m : ℤ) (x : ZMod L) : ‖plane L m x‖ ^ 2 = 1 / (L : ℝ) := by
  rw [plane, norm_mul, norm_mode, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    sq_sqrt (by positivity)]

theorem orbital (L : ℕ) [NeZero L] (t Φ : ℝ) (m : ℤ) :
    (∑ x, ‖plane L m x‖ ^ 2) = 1 ∧
    act t Φ (plane L m) = (branch L t m Φ : ℂ) • plane L m := by
  constructor
  · simp only [density, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    exact mul_div_cancel₀ _ (length_pos L).ne'
  ext x
  have he := congrFun (eigen t Φ (m : ZMod L)) x
  rw [Pi.smul_apply, smul_eq_mul, at_winding, act] at he
  rw [Pi.smul_apply, smul_eq_mul, act, plane, plane, plane]
  linear_combination Complex.ofReal (√(1 / (L : ℝ))) * he

lemma at_mode (L : ℕ) [NeZero L] (Φ : ℝ) (m : ℤ) :
    link Φ (m : ZMod L) = Complex.exp (↑((Φ - 2 * π * m) / L) * Complex.I) := by
  have hh := translate (Φ - 2 * π * m) m (m : ZMod L)
  rw [sub_add_cancel, sub_self, phase_value _ (0 : ZMod L)] at hh
  simpa using hh

theorem physical (t Φ : ℝ) (m : ℤ) (x : ZMod L) :
    physicalCurrent t Φ (plane L m) x = current L t m Φ := by
  have he : plane L m (x + 1) = ZMod.stdAddChar (m : ZMod L) * plane L m x := by
    rw [plane, plane, forward]
    ring
  have hn : plane L m x * conj (plane L m x) = Complex.ofReal (1 / (L : ℝ)) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, density]
  have hi : conj (plane L m (x + 1)) * (-(t : ℂ) * phase L Φ) * plane L m x =
      -(t : ℂ) * Complex.ofReal (1 / (L : ℝ)) * link Φ (m : ZMod L) := by
    rw [he, map_mul, link, neg_char, ← hn]
    ring
  rw [physicalCurrent, hi, at_mode, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
    Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.exp_ofReal_mul_I_im, current]
  ring

theorem derivative (L : ℕ) (t Φ : ℝ) (m : ℤ) :
    HasDerivAt (branch L t m) (-current L t m Φ) Φ := by
  have hh := ((((hasDerivAt_id' Φ).sub_const (2 * π * m)).div_const (L : ℝ)).cos).const_mul
    (-2 * t)
  convert hh using 1
  · rfl
  unfold current
  ring

end Uniform

end

end QM.Finite.Flux
