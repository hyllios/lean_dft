/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Spinor.Transport

/-!
# Sharpness already on one bond with a single column

If two real unit spinors have overlap c, their root distance
squared divided by their spinor distance squared is 1 + c.

## Main results

* `costs` evaluates both sides.
* `sharp` rules out every smaller universal constant.
-/

namespace DFT.Lattice.Bridge.Spinor

noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

def column (c s : ℝ) : Matrix (Fin 2) Unit ℂ := fun i _ => ![(c : ℂ),(s : ℂ)] i

lemma column_unit {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    (column c s)ᴴ * column c s = 1 := by
  ext i j
  have he : (c : ℂ) * c + (s : ℂ) * s = 1 := by
    exact_mod_cast (show c * c + s * s = 1 by nlinarith)
  simpa [Matrix.mul_apply, column, Fin.sum_univ_two] using he

lemma column_root {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    gramRoot (column c s) = column c s * (column c s)ᴴ := by
  have he := column_unit h
  have hp := (posSemidef_self_mul_conjTranspose (column c s)).nonneg
  apply (CFC.sqrt_eq_iff _ _ hp hp).mpr
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (column c s)ᴴ, he, Matrix.one_mul]

theorem costs {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    (∑ i, ∑ j, ‖(gramRoot (column 1 0) - gramRoot (column c s)) i j‖ ^ 2)
      = 2 * (1 - c^2) ∧
    (∑ i, ∑ j, ‖(column 1 0 - column c s) i j‖ ^ 2) = 2 * (1 - c) := by
  rw [column_root h, column_root (by norm_num : (1 : ℝ)^2 + 0^2 = 1)]
  simp [Fin.sum_univ_two, Matrix.mul_apply, column, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  constructor
  · linear_combination (c^2 + s^2 + 1) * h
  · linear_combination h

theorem sharp {K : ℝ} (h : K < 2) :
    ∃ X Y : Matrix (Fin 2) Unit ℂ, Xᴴ * X = 1 ∧ Yᴴ * Y = 1 ∧
    K * (∑ i, ∑ j, ‖(X - Y) i j‖ ^ 2) <
      ∑ i, ∑ j, ‖(gramRoot X - gramRoot Y) i j‖ ^ 2 := by
  obtain ⟨c,hc,hc'⟩ := exists_between (show max 0 (K - 1) < 1 by
    exact max_lt (by norm_num) (by linarith))
  obtain ⟨hc₀,hk⟩ := max_lt_iff.mp hc
  let s := Real.sqrt (1 - c^2)
  have he : c^2 + s^2 = 1 := by
    rw [show s^2 = 1 - c^2 from Real.sq_sqrt (by nlinarith)]
    ring
  refine ⟨column 1 0,column c s,column_unit (by norm_num),column_unit he,?_⟩
  rw [(costs he).1,(costs he).2]
  nlinarith [mul_pos (sub_pos.mpr hc') (sub_pos.mpr hk)]

end

end DFT.Lattice.Bridge.Spinor
