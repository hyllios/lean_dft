/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Topology.Pump.Mesh

/-!
# Quantized transport from the four time slices

Keeping the overlap magnitudes in the Fukui–Hatsugai–Suzuki formula
makes the cancellation of the real parts of the logarithms explicit.

## Main results

* `chern_eq_winding` evaluates the discrete torus invariant for any
  choice of outgoing and returning bonds on rings of length at least three.
-/

namespace QM.Finite.Pump

noncomputable section
open Real Matrix ComplexConjugate
open scoped Fin.CommRing

variable {L : ℕ} [NeZero L]

theorem mid_eq (b : Bool) : mid L b = (1 + phase b (1 : ZMod L)) / 2 := by
  have he : π / 2 / 2 = π / 4 := by ring
  have hs : ((√2 / 2 : ℝ) : ℂ)^2 = 1 / 2 := by
    rw [← Complex.ofReal_pow, div_pow, sq_sqrt (by norm_num)]
    norm_num
  rw [mid, chord, he, cos_pi_div_four, sin_pi_div_four, hs]
  ring

theorem mid_arg (hL : 3 ≤ L) (b : Bool) :
    (mid L b).arg = if b then step L / 2 else 0 := by
  cases b
  · simp [mid]
  let x := step L / 2
  obtain ⟨hl,hu⟩ := step_bounds hL
  have hc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by unfold x; linarith, by unfold x; linarith⟩
  have he : mid L true = (cos x : ℂ) * Complex.exp (x * Complex.I) := by
    rw [mid_eq, phase_one hL, Complex.exp_mul_I, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show step L = 2 * x by unfold x; ring, cos_two_mul, sin_two_mul]
    push_cast
    ring
  rw [he, Complex.arg_real_mul _ hc, Complex.arg_exp_mul_I, ite_eq_left (rfl : true = true)]
  rw [toIocMod_eq_self]
  unfold x; constructor <;> linarith

private lemma log_faces (hL : 3 ≤ L) (b : Bool) :
    let m := mid L b
    let z := phase b (1 : ZMod L)
    let a : ℂ := if b then step L * Complex.I else 0
    Complex.log m⁻¹ + Complex.log (m * conj z) = -a ∧
    Complex.log (z / m) + Complex.log m = a := by
  intro m z a
  have hp := phase_unit b (1 : ZMod L)
  have he : m * conj z = conj m := by
    unfold m z
    rw [mid_eq]
    simp only [map_div₀, map_add, map_one, map_ofNat]
    linear_combination hp / 2
  have hf : z / m = (conj m)⁻¹ := by
    have hz : z * conj m = m := by
      rw [← he, ← mul_assoc, mul_comm z m, mul_assoc, mul_comm z, hp, mul_one]
    rw [div_eq_iff (mid_ne hL b), mul_comm, ← div_eq_mul_inv,
      eq_div_iff (by simp [m, mid_ne hL] : conj m ≠ 0)]
    exact hz
  have ha : m.arg ≠ π := by
    rw [show m.arg = _ from mid_arg hL b]
    have := step_bounds hL
    split <;> linarith
  have hb : (conj m).arg ≠ π := by
    rw [Complex.arg_conj, ite_eq_right ha]
    linarith [Complex.neg_pi_lt_arg m]
  rw [he, hf, Complex.log_inv m ha, Complex.log_inv _ hb, Complex.log_conj _ ha]
  have h : Complex.log m - conj (Complex.log m) = a := by
    apply Complex.ext
    · simp [a, apply_ite Complex.re]
    · simp [Complex.log_im, m, mid_arg hL, a, apply_ite Complex.im]
      split <;> ring
  rw [← h]
  constructor <;> ring

theorem chern_eq_winding (hL : 3 ≤ L) (b c : Bool) :
    latticeChernNumber (mesh b c : ZMod L × Fin 4 → _) (1,0) (0,1) = (turns L b c : ℂ) := by
  rw [latticeChernNumber, Fintype.sum_prod_type, winding hL]
  have hs (k : ZMod L) :
      ∑ i : Fin 4, Complex.log (chernPlaquette (mesh b c) (1,0) (0,1) (k,i)) =
        -(if b then (step L : ℂ) * Complex.I else 0) +
          (if c then (step L : ℂ) * Complex.I else 0) := by
    rw [Fin.sum_univ_four]
    simp only [faces]
    rw [add_assoc (_ + _)]
    exact congrArg₂ (· + ·) (log_faces hL b).1 (log_faces hL c).2
  simp only [hs, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, step]
  have h : (L : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne L)
  cases b <;> cases c <;> simp <;> field_simp

end

end QM.Finite.Pump
