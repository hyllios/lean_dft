/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Natural.Orbitals

/-!
# Choosing phases in the natural basis

The opposite real signs maximize the distance of the pair
amplitudes at fixed moduli. For unequal occupations the corresponding
even doublon weight is the small quadratic root.

## Main results

* `phase_min` and `phase_search` identify the minimizing relative phase.
* `degenerate_cost` shows why orbital choice matters at equal occupations.
-/

namespace DFT.Lattice.Bridge.Natural

noncomputable section
open Real Matrix
open scoped ComplexConjugate

variable {A B : ℂ} {s c a b : ℝ}

lemma spectrum (s c a b : ℝ) (hn : a + b = 1) :
    (a : ℂ) • plus s c + (b : ℂ) • minus s c =
      gamma (s*(a-b)) 0 (c*(a-b)) := by
  have he : (a : ℂ)+(b : ℂ) = 1 := by exact_mod_cast hn
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [plus,minus,gamma] <;> first | ring1 | linear_combination he/2

theorem phase_min (h : s ^ 2 + c ^ 2 = 1) (hn : ‖A‖ ^ 2 + ‖B‖ ^ 2 = 1) :
    (pair s c (‖A‖ : ℂ) (-↑‖B‖)).cost ≤ (pair s c A B).cost := by
  have hu : ‖(‖A‖ : ℂ)‖^2+‖(-↑‖B‖ : ℂ)‖^2 = 1 := by simpa using hn
  rw [phase_cost h hu,phase_cost h hn,sub_neg_eq_add,← Complex.ofReal_add,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have he := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le A B) 2
  linarith [mul_le_mul_of_nonneg_left he (sq_nonneg s)]

lemma radial (h : s ^ 2 + c ^ 2 = 1) (r : ℝ) : R (s*r) (c*r) = r^2 := by
  unfold R
  linear_combination r^2*h

lemma orbital_low (h : s ^ 2 + c ^ 2 = 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hn : a ^ 2 + b ^ 2 = 1) :
    low (s*(a^2-b^2)) (c*(a^2-b^2)) = (a-b)^2/2 := by
  have he : 1-(a^2-b^2)^2 = (2*a*b)^2 := by
    linear_combination -(1+a^2+b^2)*hn
  rw [low,radial h,he,sqrt_sq (by positivity)]
  linarith

theorem phase_search (h : s ^ 2 + c ^ 2 = 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hn : a ^ 2 + b ^ 2 = 1) (hd : a ^ 2 ≠ b ^ 2) :
    let r := a^2-b^2
    let v := pair s c a (-↑b)
    v.fits (s*r) (c*r) ∧ v.cost = pureCost (s*r) (c*r) := by
  have hu : ‖(a : ℂ)‖^2+‖(-↑b : ℂ)‖^2 = 1 := by
    simpa only [norm_neg,Complex.norm_real,Real.norm_eq_abs,sq_abs] using hn
  have hv := orbital_data h hu
  simp only [norm_neg,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hv
  refine ⟨hv,?_⟩
  have he := State.pure_identity hv.1 hv.2.2.1
  rw [hv.2.1,hv.2.2.2,(pair_weights _ _ _ _).1,← sub_eq_add_neg,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,sq_abs] at he
  rw [pureCost,orbital_low h ha hb hn,← he]
  exact (mul_div_cancel_left₀ _ (by rw [radial h]; exact pow_ne_zero 2 (sub_ne_zero.mpr hd))).symm

theorem degenerate_cost (h : s ^ 2 + c ^ 2 = 1) (ha : 2 * a ^ 2 = 1) :
    ((pair s c a (-↑a)).fits 0 0) ∧ (pair s c a (-↑a)).cost = c^2 := by
  have hu : ‖(a : ℂ)‖^2+‖(-↑a : ℂ)‖^2 = 1 := by
    simp only [norm_neg,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    linarith
  constructor
  · simpa only [norm_neg,Complex.norm_real,Real.norm_eq_abs,sq_abs,sub_self,mul_zero]
      using orbital_data h hu
  rw [phase_cost h hu,sub_neg_eq_add,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,
    sq_abs]
  linear_combination -s^2*ha - h

end

end DFT.Lattice.Bridge.Natural
