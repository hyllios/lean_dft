/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Propagator.Static

/-!
# One imaginary datum identifies the self-energy residue

Pairing opposite imaginary frequencies discards the odd part. In this
dimer that odd part already identifies the model at any one frequency.

## Main results

* `local_sample` evaluates the local value in closed form.
* `sample_order` separates every pair of residues.
-/

namespace DFT.Lattice.Bridge.Propagator

noncomputable section
open Real Matrix QM.Green QM.Green.Dimer
open scoped InnerProductSpace

def shift (t ω r : ℝ) := ω^2+3*t^2+r
def divisor (t ω r : ℝ) := shift t ω r ^ 2 + 4*t^2*ω^2

variable {t r s e ω : ℝ}

lemma sample_line (ht : 0 < t) (hω : 0 < ω) (hr : 0 ≤ r) (he : |e| = t) :
    (divisor t ω r : ℂ) * lines e (radius t r) (Complex.I*ω) =
      -(Complex.I*ω-3*e)*(shift t ω r - 2*e*(Complex.I*ω)) := by
  let z := Complex.I * ω
  have hz : 0 < z.im := by simpa [z] using hω
  have hh : z^2 = -(ω : ℂ)^2 := by rw [show z = _ from rfl, mul_pow,Complex.I_sq,neg_one_mul]
  have hq : (e : ℂ)^2 = (t : ℂ)^2 := by exact_mod_cast (show e^2 = t^2 by rw [← he,sq_abs])
  have hs : (radius t r : ℂ)^2 = 4*(t : ℂ)^2+r := by exact_mod_cast radius_sq (t := t) hr
  have h1 : (z-↑(e-radius t r))*(z-↑(e+radius t r)) = -(shift t ω r : ℂ)-2*e*z := by
    unfold shift
    push_cast
    linear_combination hh + hq - hs
  have h2 : (divisor t ω r : ℂ) =
      (-(shift t ω r : ℂ)-2*e*z)*(-(shift t ω r : ℂ)+2*e*z) := by
    unfold divisor
    push_cast
    linear_combination 4*(e : ℂ)^2*hh - 4*(ω : ℂ)^2*hq
  have hn := mul_ne_zero (sub_ofReal_ne_zero hz (e-radius t r))
    (sub_ofReal_ne_zero hz (e+radius t r))
  rw [h1] at hn
  rw [combined e (radius_pos ht hr) hz,h1,h2,← mul_div_assoc,div_eq_iff hn]
  dsimp [z]
  ring

lemma divisor_pos (ht : 0 < t) (hω : 0 < ω) (r : ℝ) : 0 < divisor t ω r := by
  unfold divisor
  positivity

theorem local_sample (ht : 0 < t) (hω : 0 < ω) (hr : 0 ≤ r) :
    average t r (Complex.I*ω) =
      -Complex.I * ω * (((shift t ω r+6*t^2)/divisor t ω r : ℝ) : ℂ) := by
  have ha := sample_line ht hω hr (abs_of_pos ht)
  have hb := sample_line ht hω hr (show |-t| = t by simp [abs_of_pos ht])
  have hd : (divisor t ω r : ℂ) ≠ 0 := by exact_mod_cast (divisor_pos ht hω r).ne'
  rw [average,Complex.ofReal_div,← mul_div_assoc,eq_div_iff hd]
  push_cast at ha hb ⊢
  linear_combination ha/2 + hb/2

theorem sample_order (ht : 0 < t) (hω : 0 < ω) (hr : 0 ≤ r) (hs : r < s) :
    (average t r (Complex.I*ω)).im < (average t s (Complex.I*ω)).im := by
  have hp : 0 ≤ s := hr.trans hs.le
  have ha : 0 < shift t ω r := by unfold shift; positivity
  have hb : shift t ω r < shift t ω s := by unfold shift; linarith
  have hg : 0 < shift t ω r * shift t ω s + 6*t^2*(shift t ω r+shift t ω s) -
      4*t^2*ω^2 := by
    have hc : ω^2 ≤ shift t ω r := by unfold shift; nlinarith
    nlinarith [mul_pos ha (ha.trans hb),mul_le_mul_of_nonneg_left hc (sq_nonneg t),
      mul_pos (sq_pos_of_pos ht) (ha.trans hb)]
  have he : (shift t ω s+6*t^2)/divisor t ω s < (shift t ω r+6*t^2)/divisor t ω r := by
    rw [div_lt_div_iff₀ (divisor_pos ht hω s) (divisor_pos ht hω r)]
    unfold divisor
    linear_combination (mul_pos (sub_pos.mpr hb) hg)
  rw [local_sample ht hω hr,local_sample ht hω hp]
  simpa [sq] using mul_lt_mul_of_neg_left he (neg_neg_of_pos hω)

end

end DFT.Lattice.Bridge.Propagator
