/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Topology.SSH

/-!
# Flat-band paths in the Rice–Mele model

The angle increases from zero to π on the outgoing leg and decreases on
the return leg. Keeping one hopping zero isolates a two-level system.

## Main results

* `leg_spectrum`, `lowerBand` give the exact gap and occupied state.
* `loop_coordinates` describes the path around the band touching.
* `retract` contracts the retraced path within the gapped family.
-/

namespace QM.Finite.Pump

noncomputable section
open Real Matrix ComplexConjugate

variable {L : ℕ} [NeZero L]

/-- SSH hopping with a staggered site energy. -/
def riceMele (v w Δ : ℝ) (k : ZMod L) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Δ, conj (sshHopping v w k); sshHopping v w k, -Δ]

def phase (inter : Bool) (k : ZMod L) : ℂ :=
  if inter then ZMod.stdAddChar k else 1

@[simp] theorem phase_norm (b : Bool) (k : ZMod L) : ‖phase b k‖ = 1 := by
  cases b <;> simp [phase, ZMod.stdAddChar_apply]

@[simp] theorem phase_unit (b : Bool) (k : ZMod L) : conj (phase b k) * phase b k = 1 := by
  rw [Complex.conj_mul', phase_norm]; norm_num

def intra (b : Bool) (t : ℝ) : ℝ := if b then 0 else -sin t
def inter (b : Bool) (t : ℝ) : ℝ := if b then -sin t else 0

def leg (b : Bool) (t : ℝ) (k : ZMod L) := riceMele (intra b t) (inter b t) (-cos t) k

theorem leg_eq (b : Bool) (t : ℝ) (k : ZMod L) :
    leg b t k = !![-(cos t : ℂ), -conj (phase b k) * sin t;
      -phase b k * sin t, (cos t : ℂ)] := by
  cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [leg, riceMele, intra, inter, sshHopping, phase, -Complex.ofReal_sin, mul_comm]

@[simp] theorem leg_zero (b : Bool) (k : ZMod L) :
    leg b 0 k = !![(-1 : ℂ), 0; 0, 1] := by simp [leg_eq]

@[simp] theorem leg_pi (b : Bool) (k : ZMod L) :
    leg b π k = !![(1 : ℂ), 0; 0, -1] := by simp [leg_eq]

theorem leg_spectrum (b : Bool) (t : ℝ) (k : ZMod L) (E : ℂ) :
    E ∈ spectrum ℂ (leg b t k) ↔ E = -1 ∨ E = 1 := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly,
    Matrix.det_fin_two, leg_eq]
  change (E - -↑(cos t)) * (E - ↑(cos t)) -
    (0 - -conj (phase b k) * sin t) * (0 - -phase b k * sin t) = 0 ↔ _
  rw [← sub_eq_zero (a := E) (b := -1), ← sub_eq_zero (a := E) (b := 1), ← mul_eq_zero]
  apply Iff.of_eq
  congr 1
  have h : (sin t : ℂ)^2 + (cos t : ℂ)^2 = 1 := by exact_mod_cast sin_sq_add_cos_sq t
  linear_combination -h - (sin t : ℂ)^2 * phase_unit b k

/-- Occupied frame in a gauge regular on a single leg. -/
def band (b : Bool) (t : ℝ) (k : ZMod L) : Matrix (Fin 2) Unit ℂ :=
  fun i _ => ![(cos (t / 2) : ℂ), phase b k * sin (t / 2)] i

theorem overlap (b : Bool) (t : ℝ) (k l : ZMod L) :
    ((band b t k)ᴴ * band b t l) () () =
      (cos (t / 2) : ℂ)^2 + conj (phase b k) * phase b l * (sin (t / 2) : ℂ)^2 := by
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, band,
    -Complex.ofReal_sin, -Complex.ofReal_cos]
  ring

theorem lowerBand (b : Bool) (t : ℝ) (k : ZMod L) :
    (band b t k)ᴴ * band b t k = 1 ∧ leg b t k * band b t k = -band b t k := by
  constructor
  · ext ⟨⟩ ⟨⟩
    rw [overlap, phase_unit, one_mul, Matrix.one_apply_eq]
    exact_mod_cast cos_sq_add_sin_sq _
  have hs : (sin t : ℂ) = 2 * sin (t / 2) * cos (t / 2) := by
    exact_mod_cast (show sin t = _ by
      rw [← sin_two_mul, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)])
  have hc : (cos t : ℂ) = (cos (t / 2) : ℂ)^2 - (sin (t / 2) : ℂ)^2 := by
    exact_mod_cast (show cos t = cos (t / 2)^2 - sin (t / 2)^2 by
      rw [← cos_two_mul', mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)])
  have h : (sin (t / 2) : ℂ)^2 + (cos (t / 2) : ℂ)^2 = 1 := by
    exact_mod_cast sin_sq_add_cos_sq _
  ext i j
  fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two, leg_eq, band, hs, hc,
    -Complex.ofReal_sin, -Complex.ofReal_cos]
  · linear_combination -(cos (t / 2) : ℂ) * h -
      2 * cos (t / 2) * (sin (t / 2) : ℂ)^2 * phase_unit b k
  · linear_combination -phase b k * sin (t / 2) * h

/-- Unfolding the return leg gives a single circular parametrization. -/
theorem loop_coordinates (b : Bool) (t : ℝ) :
    let x := if b then sin t else -sin t
    (intra b t - inter b t, -cos t) = (x, -cos t) ∧
    (intra (!b) (2 * π - t) - inter (!b) (2 * π - t), -cos (2 * π - t)) =
      (x, -cos t) := by
  cases b <;> simp [intra, inter, sin_two_pi_sub, cos_two_pi_sub]

/-- Shrink the retraced excursion by a fraction s, preserving its gap. -/
def excursion (s t : ℝ) (k : ZMod L) := leg false (s * min t (2 * π - t)) k

theorem retract (k : ZMod L) :
    Continuous (fun p : ℝ × ℝ => excursion p.1 p.2 k) ∧
    (∀ s, excursion s 0 k = excursion s (2 * π) k) ∧
    (∀ t, excursion 0 t k = leg false 0 k) ∧
    (∀ t, excursion 1 t k = leg false (min t (2 * π - t)) k) ∧
    ∀ s t (E : ℂ), E ∈ spectrum ℂ (excursion s t k) ↔ E = -1 ∨ E = 1 := by
  refine ⟨?_, ?_, by simp [excursion], by simp [excursion], fun _ _ => leg_spectrum _ _ k⟩
  · refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      simp only [excursion, leg_eq, Fin.zero_eta, Fin.mk_one] <;> fun_prop
  · simp [excursion, min_eq_left (show 0 ≤ 2 * π by positivity),
      min_eq_right (show 0 ≤ 2 * π by positivity)]

end

end QM.Finite.Pump
