/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Bands.Boundary.EndMode

/-!
# Modes with energy opposite in sign to the edge potential

The far end enters the recurrence with factor r to the
power of the chain length. Even an exponentially weak
field can therefore control the whole occupied subspace.

## Main results

* `mode_bound` estimates a mode at the first site.
* `tail_mass` sums the geometric coefficients.
-/

namespace QM.Finite.Bands.Boundary

noncomputable section
open Matrix Real QM.Finite
open scoped InnerProductSpace

namespace SSH

variable {N : ℕ} {r w h e : ℝ}

def tail (r h : ℝ) (i : Site N) : ℝ :=
  ∑ j : Fin N, r^(j.val+1)*‖mode r h i (a j.succ)‖

lemma separation (hr : 0 < r) (hh : r ^ N ≤ |h|) (he : e * h ≤ 0) :
    0 < |e - h| ∧ |e| ≤ |e - h| ∧ r^N ≤ |e - h| := by
  have he' : e^2 ≤ (e-h)^2 := by nlinarith [sq_nonneg h]
  have hh' : h^2 ≤ (e-h)^2 := by nlinarith [sq_nonneg e]
  have hs : |h| ≤ |e - h| := sq_le_sq.mp hh'
  exact ⟨lt_of_lt_of_le (by positivity : 0 < r^N) (hh.trans hs),
    sq_le_sq.mp he',hh.trans hs⟩

theorem mode_bound (hr : 0 < r) (hh : r ^ N ≤ |h|) (i : Site N)
    (he : energy r h i * h ≤ 0) :
    ‖mode r h i (a 0)‖ ≤ r*‖mode r h i (b (Fin.last N))‖ + tail r h i := by
  obtain ⟨hp,hl,hb⟩ := separation hr hh he
  have hid := eq_sub_of_add_eq (edge_identity r h i)
  apply le_of_mul_le_mul_left _ hp
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,← norm_mul,hid]
  refine (norm_sub_le _ _).trans ?_
  rw [mul_add,norm_mul,norm_mul,norm_pow,norm_neg,norm_mul,
    ← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hr]
  apply add_le_add
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hb (by positivity)
  · apply mul_le_mul hl _ (norm_nonneg _) hp.le
    refine (norm_sum_le _ _).trans ?_
    simp only [tail,norm_mul,norm_pow,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact le_rfl

theorem tail_mass (N : ℕ) (hr : 0 < r) (hr' : r < 1) :
    (∑ j : Fin N, r^(j.val+1)) ≤ r/(1-r) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => r^(j+1)) N]
  simp_rw [pow_succ]
  rw [← Finset.sum_mul,geom_sum_eq hr'.ne,div_mul_eq_mul_div]
  rw [show r-1 = -(1-r) by ring,div_neg,← neg_div]
  apply div_le_div_of_nonneg_right _ (by linarith)
  nlinarith [mul_pos hr (by positivity : 0 < r^N)]

end SSH

end

end QM.Finite.Bands.Boundary
