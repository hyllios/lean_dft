/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Topology.Pump.Mixing

/-!
# Exact propagation on a flat-band leg

The frame rotating with the instantaneous eigenvectors has a constant
generator. We use the departure site first on each leg and strip off
the fixed Peierls phase of the destination site.

## Main results

* `rotating_deriv` includes the off-diagonal term due to frame motion.
* `drive` is the laboratory-frame Schrödinger equation.
* `propagate_norm` proves probability conservation for arbitrary input.
-/

namespace QM.Finite.Pump

noncomputable section
open Real ComplexConjugate
open Complex (I)

def lo (ε : ℝ) (u v : ℂ) (t : ℝ) := amp ε t * u + mix ε t * v
def hi (ε : ℝ) (u v : ℂ) (t : ℝ) := -(mix ε t : ℂ) * u + conj (amp ε t) * v

def src (ε : ℝ) (u v : ℂ) (t : ℝ) :=
  cos (ε*t) * lo ε u v t - sin (ε*t) * hi ε u v t

def dst (ε : ℝ) (u v : ℂ) (t : ℝ) :=
  sin (ε*t) * lo ε u v t + cos (ε*t) * hi ε u v t

private lemma osc_deriv (ε t : ℝ) :
    HasDerivAt (osc ε) (cos (freq ε * t)) t := by
  have hd := (((hasDerivAt_id' t).const_mul (freq ε)).sin).div_const (freq ε)
  simpa [osc, (freq_pos ε).ne'] using! hd

private lemma carrier_deriv (ε t : ℝ) :
    HasDerivAt (fun s => cos (freq ε * s)) (-(1+ε^2) * osc ε t) t := by
  convert ((hasDerivAt_id' t).const_mul (freq ε)).cos using 1
  rw [← freq_sq, osc]
  have h := (freq_pos ε).ne'
  field_simp

theorem rotating_deriv (ε t : ℝ) (u v : ℂ) :
    HasDerivAt (lo ε u v) (I * lo ε u v t + ε * hi ε u v t) t ∧
    HasDerivAt (hi ε u v) (-I * hi ε u v t - ε * lo ε u v t) t := by
  have hc := (carrier_deriv ε t).ofReal_comp
  have hs := (osc_deriv ε t).ofReal_comp
  have hB := ((osc_deriv ε t).const_mul ε).ofReal_comp
  have hA := hc.add (hs.mul_const I)
  have hD := hc.sub (hs.mul_const I)
  have he (s : ℝ) : conj (amp ε s) = cos (freq ε*s) - osc ε s * I := by
    simp [amp, sub_eq_add_neg, -Complex.ofReal_cos]
  constructor
  · convert (hA.mul_const u).add (hB.mul_const v) using 1
    · rfl
    rw [hi, he]
    simp only [lo, amp, mix, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_neg,
      Complex.ofReal_pow, Complex.ofReal_one]
    linear_combination (osc ε t : ℂ) * u * Complex.I_sq
  · simp only [funext (fun s => show hi ε u v s = -(mix ε s : ℂ) * u +
      (cos (freq ε*s) - osc ε s * I) * v by rw [hi, he])]
    convert (hB.neg.mul_const u).add (hD.mul_const v) using 1
    · rfl
    simp only [lo, amp, mix, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_neg,
      Complex.ofReal_pow, Complex.ofReal_one]
    linear_combination (osc ε t : ℂ) * v * Complex.I_sq

private lemma rotate (x : ℝ) (a b : ℂ) :
    let u := (cos x : ℂ) * a - sin x * b
    let v := (sin x : ℂ) * a + cos x * b
    cos (2*x) * u + sin (2*x) * v = (cos x : ℂ) * a + sin x * b ∧
    sin (2*x) * u - cos (2*x) * v = (sin x : ℂ) * a - cos x * b := by
  have h : (cos x : ℂ)^2 + (sin x : ℂ)^2 = 1 := by exact_mod_cast cos_sq_add_sin_sq x
  dsimp only
  rw [cos_two_mul', sin_two_mul]
  simp only [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat]
  constructor
  · linear_combination ((cos x : ℂ) * a + sin x * b) * h
  · linear_combination ((sin x : ℂ) * a - cos x * b) * h

theorem drive (ε t : ℝ) (u v : ℂ) :
    HasDerivAt (src ε u v)
      (I * (cos (2*ε*t) * src ε u v t + sin (2*ε*t) * dst ε u v t)) t ∧
    HasDerivAt (dst ε u v)
      (I * (sin (2*ε*t) * src ε u v t - cos (2*ε*t) * dst ε u v t)) t := by
  have hx := (hasDerivAt_id' t).const_mul ε
  have hc := hx.cos.ofReal_comp
  have hs := hx.sin.ofReal_comp
  obtain ⟨hl,hh⟩ := rotating_deriv ε t u v
  obtain ⟨h₁,h₂⟩ := rotate (ε*t) (lo ε u v t) (hi ε u v t)
  rw [mul_assoc (2 : ℝ), src, dst]
  constructor
  · convert (hc.mul hl).sub (hs.mul hh) using 1
    · rfl
    rw [h₁]
    push_cast
    ring
  · convert (hs.mul hl).add (hc.mul hh) using 1
    · rfl
    rw [h₂]
    push_cast
    ring

private lemma rotate_norm {a : ℂ} {c : ℝ}
    (h : Complex.normSq a + c ^ 2 = 1) (u v : ℂ) :
    Complex.normSq (a * u + c * v) + Complex.normSq (-(c : ℂ) * u + conj a * v) =
      Complex.normSq u + Complex.normSq v := by
  have he : a * conj a + (c : ℂ)^2 = 1 := by
    rw [Complex.mul_conj]; exact_mod_cast h
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add, ← Complex.mul_conj, map_add, map_mul, map_neg,
    Complex.conj_ofReal, starRingEnd_self_apply]
  linear_combination (u * conj u + v * conj v) * he

theorem propagate_norm (ε t : ℝ) (u v : ℂ) :
    Complex.normSq (src ε u v t) + Complex.normSq (dst ε u v t) =
      Complex.normSq u + Complex.normSq v := by
  have h : Complex.normSq (cos (ε*t) : ℂ) + (-sin (ε*t))^2 = 1 := by
    rw [Complex.normSq_ofReal, neg_sq, ← sq, cos_sq_add_sin_sq]
  have he := rotate_norm h (lo ε u v t) (hi ε u v t)
  simp only [Complex.conj_ofReal, Complex.ofReal_neg, neg_neg, neg_mul, ← sub_eq_add_neg] at he
  exact he.trans (rotate_norm (amp_norm ε t) u v)

end

end QM.Finite.Pump
