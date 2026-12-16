/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Topology.Pump.Leg
import QM.Finite.Topology.WannierCentre

/-!
# Lifting the polarization on a finite ring

All momentum links trace the same chord. Its argument stays on the
principal branch even when the argument of the product jumps.

## Main results

* `lift_phases` gives one real lift of the Berry phase and Wannier sum.
* `winding` counts the signed turns of a two-leg path.
-/

namespace QM.Finite.Pump

noncomputable section
open Real Matrix ComplexConjugate

variable {L : ℕ} [NeZero L]

def step (L : ℕ) : ℝ := 2 * π / L

omit [NeZero L] in
theorem step_bounds (hL : 3 ≤ L) : 0 < step L ∧ step L < π := by
  have h : (2 : ℝ) < L := by exact_mod_cast (show 2 < L by omega)
  unfold step
  exact ⟨by positivity, (div_lt_iff₀ (by positivity : 0 < (L : ℝ))).mpr
    (by rw [mul_comm]; exact mul_lt_mul_of_pos_left h pi_pos)⟩

theorem phase_one (hL : 3 ≤ L) :
    phase true (1 : ZMod L) = Complex.exp (step L * Complex.I) := by
  simp only [phase, ↓reduceIte, ZMod.stdAddChar_apply, ZMod.toCircle_apply,
    ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (show 1 < L by omega), Nat.cast_one, step,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_ofNat]
  congr 1
  ring

theorem phase_add (b : Bool) (k l : ZMod L) :
    phase b (k+l) = phase b k * phase b l := by
  cases b <;> simp [phase, AddChar.map_add_eq_mul]

def chord (L : ℕ) [NeZero L] (b : Bool) (t : ℝ) : ℂ :=
  (cos (t / 2) : ℂ)^2 + phase b (1 : ZMod L) * (sin (t / 2) : ℂ)^2

theorem band_link (b : Bool) (t : ℝ) (k : ZMod L) :
    overlapLink (band b t) 1 k = chord L b t := by
  rw [overlapLink, det_unique]
  change ((band b t k)ᴴ * band b t (k + 1)) () () = _
  rw [overlap, phase_add, ← mul_assoc, phase_unit, one_mul, chord]

@[simp] theorem chord_false (t : ℝ) : chord L false t = 1 := by
  simp only [chord, phase, Bool.false_eq_true, ↓reduceIte, one_mul]
  exact_mod_cast cos_sq_add_sin_sq _

theorem chord_slit (hL : 3 ≤ L) (b : Bool) (t : ℝ) : chord L b t ∈ Complex.slitPlane := by
  cases b
  · simp
  by_cases hs : sin (t / 2) = 0
  · have hc : cos (t / 2)^2 = 1 := by simpa [hs] using cos_sq_add_sin_sq (t / 2)
    simp only [chord, hs, Complex.ofReal_zero, zero_pow (by decide : 2 ≠ 0), mul_zero,
      add_zero, ← Complex.ofReal_pow, hc, Complex.ofReal_one]
    simp
  apply Complex.mem_slitPlane_iff.mpr
  right
  have hp := sin_pos_of_pos_of_lt_pi (step_bounds hL).1 (step_bounds hL).2
  rw [chord, phase_one hL, ← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.add_im,
    Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
    mul_zero, zero_add]
  rw [Complex.exp_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos, Complex.add_im,
    Complex.ofReal_im, zero_add, Complex.mul_I_im, Complex.ofReal_re]
  exact (mul_pos hp (sq_pos_of_ne_zero hs)).ne'

def liftPhase (L : ℕ) [NeZero L] (b : Bool) (t : ℝ) := -(L : ℝ) * (chord L b t).arg

theorem lift_continuous (hL : 3 ≤ L) (b : Bool) : Continuous (liftPhase L b) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact continuousAt_const.mul ((Complex.continuousAt_arg (chord_slit hL b t)).comp
    (show ContinuousAt (chord L b) t by unfold chord; fun_prop))

theorem lift_phases (hL : 3 ≤ L) (b : Bool) (t : ℝ) (k : ZMod L) :
    (liftPhase L b t : Real.Angle) = (discreteBerryPhase (band b t : ZMod L → _) : Real.Angle) ∧
    ((wannierTransport (band b t) k L).charpoly.roots.map (fun z : ℂ => (z.arg : Real.Angle))).sum =
      (liftPhase L b t : Real.Angle) := by
  have hn (l : ZMod L) : overlapLink (band b t) 1 l ≠ 0 := by
    rw [band_link]; exact Complex.slitPlane_ne_zero (chord_slit hL b t)
  rw [wannierCentre_phase_sum _ _ hn]
  suffices h : (liftPhase L b t : Real.Angle) =
      (discreteBerryPhase (band b t : ZMod L → _) : Real.Angle) from ⟨h, h.symm⟩
  simp only [liftPhase, discreteBerryPhase, berryOverlapProduct, band_link, Finset.prod_const,
    Finset.card_univ, ZMod.card, neg_mul, Real.Angle.coe_neg, Complex.arg_pow_coe_angle,
    ← Real.Angle.coe_nsmul, nsmul_eq_mul]

theorem lift_endpoints (hL : 3 ≤ L) (b : Bool) :
    liftPhase L b 0 = 0 ∧ liftPhase L b π = if b then -(2 * π) else 0 := by
  constructor
  · simp [liftPhase, chord]
  cases b
  · simp [liftPhase]
  have hb := step_bounds hL
  have ha : (phase true (1 : ZMod L)).arg = step L := by
    rw [phase_one hL, Complex.arg_exp_mul_I, toIocMod_eq_self]
    constructor <;> linarith
  simp only [liftPhase, chord, sin_pi_div_two, cos_pi_div_two, Complex.ofReal_zero,
    Complex.ofReal_one, one_pow, mul_one, zero_pow (by decide : 2 ≠ 0), zero_add, ha, ↓reduceIte]
  unfold step
  field_simp

/-- Angle at the end of the return leg, matching the lifts at the turn. -/
def turns (L : ℕ) [NeZero L] (out back : Bool) :=
  ((liftPhase L out π - liftPhase L out 0) +
    (liftPhase L back 0 - liftPhase L back π)) / (2 * π)

theorem winding (hL : 3 ≤ L) (out back : Bool) :
    turns L out back = (if back then 1 else 0) - (if out then 1 else 0) := by
  rw [turns, (lift_endpoints hL out).1, (lift_endpoints hL out).2,
    (lift_endpoints hL back).1, (lift_endpoints hL back).2]
  cases out <;> cases back <;> simp [pi_ne_zero]

end

end QM.Finite.Pump
