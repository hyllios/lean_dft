/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Collective.Pressure

/-!
# Response bound under an extensive number penalty

Compare the free energy at the applied field with its value at a
slightly larger field. A fixed increment works even for tiny sources.

## Main results

* `suppression` bounds the positive-field response uniformly in the level.
-/

namespace DFT.Lattice.Bridge.Collective

noncomputable section
open Matrix QM.ManyBody Finset HardCore

variable {L : ℕ}

open Real QM.Finite

variable (m : Level L) {β h : ℝ} (hL : 0 < L) (hb : 0 < β)

include hL hb in
lemma positive_field (hh : 0 ≤ h) : 0 ≤ magnet m β h := by
  rcases hh.eq_or_lt with he|he
  · rw [← he,bare_response]
  have hp := secant m hb h 0
  have hn := secant m hb 0 h
  rw [bare_response] at hn
  apply nonneg_of_mul_nonneg_right _ (show (0 : ℝ) < L*h by positivity)
  linarith

include hL hb in
lemma increment (h δ : ℝ) :
    2*δ*magnet m β h ≤ (h+δ)^2 + log (L+1 : ℝ)/L/β := by
  have hp := (lower_free m hb (h+δ)).trans (secant m hb h (h+δ))
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < L by positivity)
  rw [mul_add,← mul_div_assoc,mul_div_cancel₀ _ (by positivity : (L : ℝ) ≠ 0)]
  linarith [free_le_zero m hb h]

include hL hb in
theorem suppression (hh : 0 < h) :
    0 ≤ magnet m β h ∧ magnet m β h ≤ 2*h + log (L+1 : ℝ)/(2*β*h*L) := by
  refine ⟨positive_field m hL hb hh.le,?_⟩
  have hi := increment m hL hb h h
  field_simp at hi ⊢
  linarith

end

end DFT.Lattice.Bridge.Collective
