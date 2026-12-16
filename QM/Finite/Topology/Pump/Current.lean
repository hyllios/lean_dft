/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Topology.Pump.Drive
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Schrödinger motion and physical current on a leg

The two legs use opposite site order. In physical sublattice order the
Hamiltonian is precisely the Rice–Mele matrix of the static calculation.

## Main results

* `schrodinger` restores the Bloch phase in the wavefunction.
* `bond_current` identifies the physical current into the destination.
* `integrated` evaluates its integral for arbitrary incident amplitudes.
-/

namespace QM.Finite.Pump

noncomputable section
open Real Matrix ComplexConjugate
open Complex (I)

variable {L : ℕ} [NeZero L]

def angle (back : Bool) (θ : ℝ) := if back then π - θ else θ

def wave (back b : Bool) (k : ZMod L) (ε : ℝ) (u v : ℂ) (t : ℝ) : Fin 2 → ℂ :=
  if back then ![conj (phase b k) * dst ε u v t, src ε u v t]
  else ![src ε u v t, phase b k * dst ε u v t]

theorem schrodinger (back b : Bool) (k : ZMod L) (ε t : ℝ) (u v : ℂ) :
    HasDerivAt (wave back b k ε u v)
      (-I • (leg b (angle back (2*ε*t)) k *ᵥ wave back b k ε u v t)) t := by
  obtain ⟨hx,hy⟩ := drive ε t u v
  refine hasDerivAt_pi.mpr fun i => ?_
  cases back <;> fin_cases i <;>
    simp only [wave, leg_eq, angle, Bool.false_eq_true, ↓reduceIte, Fin.zero_eta,
      Fin.mk_one, Pi.smul_apply, smul_eq_mul, sin_pi_sub, cos_pi_sub, Complex.ofReal_neg,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.of_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · apply hx.congr_deriv
    linear_combination -I * sin (2*ε*t) * dst ε u v t * phase_unit b k
  · apply (hy.const_mul (phase b k)).congr_deriv
    ring
  · apply (hy.const_mul (conj (phase b k))).congr_deriv
    ring
  · apply hx.congr_deriv
    linear_combination -I * sin (2*ε*t) * dst ε u v t * phase_unit b k

/-- Particle current into the second site in the order of the leg. -/
def flux (ε : ℝ) (u v : ℂ) (t : ℝ) : ℝ :=
  2 * (conj (dst ε u v t) * (-(sin (2*ε*t) : ℂ)) * src ε u v t).im

theorem bond_current (back b : Bool) (k : ZMod L) (ε t : ℝ) (u v : ℂ) :
    let i : Fin 2 := if back then 0 else 1
    let j : Fin 2 := if back then 1 else 0
    let ψ := wave back b k ε u v t
    2 * (conj (ψ i) * leg b (angle back (2*ε*t)) k i j * ψ j).im = flux ε u v t := by
  dsimp only [flux]
  congr 2
  cases back <;> simp only [wave, leg_eq, angle, Bool.false_eq_true, ↓reduceIte,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sin_pi_sub,
    Matrix.of_apply, map_mul, starRingEnd_self_apply] <;>
    linear_combination -conj (dst ε u v t) * sin (2*ε*t) * src ε u v t * phase_unit b k

theorem continuity (ε t : ℝ) (u v : ℂ) :
    HasDerivAt (fun s => Complex.normSq (dst ε u v s)) (flux ε u v t) t := by
  simp only [Complex.normSq_eq_norm_sq]
  apply (drive ε t u v).2.norm_sq.congr_deriv
  rw [real_inner_eq_re_inner ℂ]
  change 2 * ((I * _ : ℂ) * conj (dst ε u v t)).re = _
  simp only [flux, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.sub_re,
    Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.neg_re, Complex.neg_im]
  ring

@[simp] theorem start_src (ε : ℝ) (u v : ℂ) : src ε u v 0 = u := by
  simp [src, lo, amp, mix, osc]

@[simp] theorem start_dst (ε : ℝ) (u v : ℂ) : dst ε u v 0 = v := by
  simp [dst, hi, amp, mix, osc]

theorem finish {ε : ℝ} (he : 0 < ε) (u v : ℂ) :
    src ε u v (duration ε) = -hi ε u v (duration ε) ∧
    dst ε u v (duration ε) = lo ε u v (duration ε) := by
  have h : ε * duration ε = π / 2 := by unfold duration; field_simp
  simp [src, dst, h, -Complex.ofReal_sin, -Complex.ofReal_cos]

def transfer (ε : ℝ) (u v : ℂ) := ∫ t in (0 : ℝ)..duration ε, flux ε u v t

theorem integrated {ε : ℝ} (he : 0 < ε) (u v : ℂ) :
    transfer ε u v = Complex.normSq (lo ε u v (duration ε)) - Complex.normSq v := by
  have hc : Continuous (flux ε u v) := by
    have hx : Continuous (src ε u v) := continuous_iff_continuousAt.mpr fun t =>
      (drive ε t u v).1.continuousAt
    have hy : Continuous (dst ε u v) := continuous_iff_continuousAt.mpr fun t =>
      (drive ε t u v).2.continuousAt
    unfold flux
    fun_prop
  rw [transfer, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => continuity ε t u v) (hc.intervalIntegrable _ _), start_dst, (finish he u v).2]

end

end QM.Finite.Pump
