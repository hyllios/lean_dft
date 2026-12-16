/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Matrix.Mul

/-!
# Plane waves in a threaded ring

A positive flux gives a positive phase to the forward hopping.
The backward hopping is its complex conjugate.

## Main results

* `eigen` computes the action on every character.
* `translate` reduces arbitrary flux to a shifted momentum.
* `dispersion` evaluates each level in real trigonometric form.
-/

namespace QM.Finite.Flux

noncomputable section
open Matrix Real
open scoped ComplexConjugate

namespace Uniform

variable {L : ℕ} [NeZero L] {Φ t : ℝ}

def phase (L : ℕ) (Φ : ℝ) : ℂ := Circle.exp (Φ / L)

def mode (k x : ZMod L) : ℂ := ZMod.stdAddChar (x * k)

def link (Φ : ℝ) (k : ZMod L) := phase L Φ * ZMod.stdAddChar (-k)

def level (t Φ : ℝ) (k : ZMod L) := -2 * t * (link Φ k).re

def act (t Φ : ℝ) (u : ZMod L → ℂ) (x : ZMod L) :=
  -(t : ℂ) * (phase L Φ * u (x - 1) + conj (phase L Φ) * u (x + 1))

lemma norm_mode (k x : ZMod L) : ‖mode k x‖ = 1 := by
  simp [mode, ZMod.stdAddChar_apply]

lemma neg_char (k : ZMod L) : ZMod.stdAddChar (-k) = conj (ZMod.stdAddChar k) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj]

lemma backward (k x : ZMod L) :
    mode k (x - 1) = ZMod.stdAddChar (-k) * mode k x := by
  rw [mode, mode, ← AddChar.map_add_eq_mul, sub_mul, one_mul, sub_eq_neg_add]

lemma forward (k x : ZMod L) :
    mode k (x + 1) = ZMod.stdAddChar k * mode k x := by
  rw [mode, mode, ← AddChar.map_add_eq_mul, add_mul, one_mul, add_comm]

theorem eigen (t Φ : ℝ) (k : ZMod L) :
    act t Φ (mode k) = (level t Φ k : ℂ) • mode k := by
  ext x
  have he := Complex.add_conj (link Φ k)
  simp only [link, neg_char, map_mul, starRingEnd_self_apply] at he
  rw [act, backward, forward, neg_char, Pi.smul_apply, smul_eq_mul, level, link, neg_char]
  push_cast at he ⊢
  linear_combination -(t : ℂ) * mode k x * he

lemma phase_add (L : ℕ) [NeZero L] (Φ : ℝ) (m : ℤ) :
    phase L (Φ + 2 * π * m) = phase L Φ * ZMod.stdAddChar (m : ZMod L) := by
  rw [phase, phase, add_div, Circle.exp_add, Circle.coe_mul, ZMod.stdAddChar_coe, Circle.coe_exp]
  push_cast
  congr 2
  ring

theorem translate (Φ : ℝ) (m : ℤ) (k : ZMod L) :
    link (Φ + 2 * π * m) k = link Φ (k - (m : ZMod L)) := by
  rw [link, phase_add, link, mul_assoc, ← AddChar.map_add_eq_mul, neg_sub, sub_eq_add_neg]

lemma phase_value (Φ : ℝ) (k : ZMod L) :
    link Φ k = Complex.exp (↑((Φ - 2 * π * k.val) / L) * Complex.I) := by
  rw [link, phase, Circle.coe_exp, neg_char, ZMod.stdAddChar_apply, ZMod.toCircle_apply,
    ← Complex.exp_conj, ← Complex.exp_add]
  push_cast
  congr 1
  simp only [map_mul, map_div₀, map_natCast, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

theorem dispersion (t Φ : ℝ) (k : ZMod L) :
    level t Φ k = -2 * t * cos ((Φ - 2 * π * k.val) / L) := by
  rw [level, phase_value, Complex.exp_ofReal_mul_I_re]

end Uniform

end

end QM.Finite.Flux
