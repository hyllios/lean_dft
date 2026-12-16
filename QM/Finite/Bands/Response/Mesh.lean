/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Bands.Response.Weights
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# An antiperiodic metallic band on four quarters

Write the quarter size as n+1. Relative to the Fermi points
the angles are odd multiples of half the mesh spacing.

## Main results

* `level_lower` gives a linear lower bound at the Fermi points.
* `difference` gives the exact spacing between successive energies.
* `curvature` controls the correction to the linear dispersion.
-/

namespace QM.Finite.Bands.Response

noncomputable section
open Matrix Real QM.Finite
open scoped Matrix.Norms.L2Operator

variable {β x y : ℝ}

namespace Metal

variable {n j : ℕ}

def size (n : ℕ) : ℝ := n+1
def step (n : ℕ) := π/(4*size n)
def angle (n j : ℕ) := (2*j+1 : ℝ)*step n
def level (n j : ℕ) := 2*sin (angle n j)
def velocity (n j : ℕ) := cos ((j+1 : ℝ)*step n*2)

lemma size_pos (n : ℕ) : 0 < size n := by unfold size; positivity
lemma step_pos (n : ℕ) : 0 < step n := by unfold step size; positivity
lemma step_mul (n : ℕ) : 4*size n*step n = π := by unfold step size; field_simp

lemma angle_pos (n j : ℕ) : 0 < angle n j := mul_pos (by positivity) (step_pos n)

lemma angle_bound (hj : j ≤ n) : angle n j < π/2 := by
  have hh := step_mul n
  unfold size at hh
  unfold angle
  have he : (j : ℝ) ≤ n := by exact_mod_cast hj
  nlinarith [step_pos n,mul_le_mul_of_nonneg_right he (step_pos n).le]

theorem level_lower (hj : j ≤ n) : (2*j+1 : ℝ)/size n ≤ level n j := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_sin (angle_pos _ _).le
    (angle_bound hj).le) (by norm_num : (0 : ℝ) ≤ 2))
  apply le_of_eq
  unfold angle step size
  field_simp
  ring

lemma level_pos (hj : j ≤ n) : 0 < level n j :=
  lt_of_lt_of_le (div_pos (by positivity) (size_pos n)) (level_lower hj)

lemma top (n : ℕ) : 1 ≤ level n n := by
  refine le_trans ?_ (level_lower le_rfl)
  rw [le_div_iff₀ (size_pos n)]
  unfold size
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

lemma rising (hj : j < n) : level n j < level n (j+1) := by
  have hh : angle n j < angle n (j+1) := by
    unfold angle
    push_cast
    nlinarith [step_pos n]
  exact mul_lt_mul_of_pos_left (sin_lt_sin_of_lt_of_le_pi_div_two
    (by linarith [angle_pos n j,pi_pos]) (angle_bound hj).le hh) (by norm_num)

theorem difference (n j : ℕ) :
    level n (j+1)-level n j = 4*sin (step n)*velocity n j := by
  rw [level,level,← mul_sub,sin_sub_sin]
  rw [show (angle n (j+1)+angle n j)/2 = (j+1 : ℝ)*step n*2 by
    unfold angle; push_cast; ring]
  rw [show (angle n (j+1)-angle n j)/2 = step n by unfold angle; push_cast; ring]
  unfold velocity
  ring

theorem curvature (hj : j ≤ n) : 1-velocity n j ≤ (level n j)^2 := by
  let t := (j+1 : ℝ)*step n
  have ht : 0 < t := mul_pos (by positivity) (step_pos n)
  have he : t ≤ angle n j := by
    unfold t angle
    nlinarith [mul_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ j) (step_pos n).le]
  have hs := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos] : -(π/2) ≤ t)
    (angle_bound hj).le he
  have hn := sin_nonneg_of_nonneg_of_le_pi ht.le (by linarith [angle_bound hj,pi_pos])
  change 1-cos (t*2) ≤ (2*sin (angle n j))^2
  rw [mul_comm t,cos_two_mul]
  nlinarith [sin_sq_add_cos_sq t]

end Metal

end

end QM.Finite.Bands.Response
