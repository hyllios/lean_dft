/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Flux.Mode

/-!
# Choosing the lowest winding number

The difference from the central Fourier level factors into
two sines. Their signs select a full flux interval, with
strictness away from the endpoints.

## Main results

* `level_le` and `level_lt` prove the ordering on the principal interval.
* `branch_min` shifts it to an arbitrary winding number.
-/

namespace QM.Finite.Flux

noncomputable section
open Matrix Real
open scoped ComplexConjugate

namespace Uniform

variable {L : ℕ} [NeZero L] {Φ t : ℝ}

def principal (L : ℕ) (t Φ : ℝ) := -2 * t * cos (Φ / L)

def branch (L : ℕ) (t : ℝ) (m : ℤ) (Φ : ℝ) := principal L t (Φ - 2 * π * m)

lemma length_pos (L : ℕ) [NeZero L] : (0 : ℝ) < L := by
  exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)

lemma factor (k : ZMod L) (t Φ : ℝ) :
    level t Φ k - principal L t Φ =
      4 * t * sin (π * k.val / L) * sin ((π * k.val - Φ) / L) := by
  rw [dispersion, principal, ← mul_sub, cos_sub_cos]
  rw [show ((Φ - 2 * π * k.val) / L + Φ / L) / 2 =
    -((π * k.val - Φ) / L) by ring, show ((Φ - 2 * π * k.val) / L - Φ / L) / 2 =
    -(π * k.val / L) by ring, sin_neg, sin_neg]
  ring

lemma wave_bounds {k : ZMod L} (hk : k ≠ 0) :
    π ≤ π * k.val ∧ π * k.val + π ≤ π * L := by
  have hh : k.val ≠ 0 := by simpa using hk
  have ha : (1 : ℝ) ≤ k.val := by exact_mod_cast (show 1 ≤ k.val by omega)
  have hb : (k.val : ℝ) + 1 ≤ L := by exact_mod_cast k.val_lt
  constructor <;> nlinarith [pi_pos]

lemma level_lt (ht : 0 < t) (h : |Φ| < π) {k : ZMod L} (hk : k ≠ 0) :
    principal L t Φ < level t Φ k := by
  obtain ⟨hl,hu⟩ := wave_bounds hk
  have hh := length_pos L
  rw [← sub_pos, factor]
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  have ha : 0 < sin (π * k.val / L) := sin_pos_of_pos_of_lt_pi
    (div_pos (by linarith [pi_pos]) hh) ((div_lt_iff₀ hh).mpr (by linarith [pi_pos]))
  have hb : 0 < sin ((π * k.val - Φ) / L) := sin_pos_of_pos_of_lt_pi
    (div_pos (by linarith) hh) ((div_lt_iff₀ hh).mpr (by linarith))
  positivity

lemma level_le (ht : 0 < t) (h : |Φ| ≤ π) (k : ZMod L) :
    principal L t Φ ≤ level t Φ k := by
  by_cases hk : k = 0
  · simp [hk, principal, dispersion]
  obtain ⟨hl,hu⟩ := wave_bounds hk
  have hh := length_pos L
  rw [← sub_nonneg, factor]
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  have ha : 0 ≤ sin (π * k.val / L) := sin_nonneg_of_nonneg_of_le_pi
    (by positivity) ((div_le_iff₀ hh).mpr (by linarith [pi_pos]))
  have hb : 0 ≤ sin ((π * k.val - Φ) / L) := sin_nonneg_of_nonneg_of_le_pi
    (div_nonneg (by linarith) hh.le) ((div_le_iff₀ hh).mpr (by linarith))
  positivity

lemma level_shift (t Φ : ℝ) (m : ℤ) (k : ZMod L) :
    level t Φ k = level t (Φ - 2 * π * m) (k - (m : ZMod L)) := by
  rw [level, level, ← translate, sub_add_cancel]

lemma at_winding (L : ℕ) [NeZero L] (t Φ : ℝ) (m : ℤ) :
    level t Φ (m : ZMod L) = branch L t m Φ := by
  rw [level_shift t Φ m, sub_self]
  simp [dispersion, branch, principal]

theorem branch_min (ht : 0 < t) {m : ℤ} (h : |Φ - 2 * π * m| ≤ π) (k : ZMod L) :
    branch L t m Φ ≤ level t Φ k := by
  rw [level_shift t Φ m]
  exact level_le ht h _

end Uniform

end

end QM.Finite.Flux
