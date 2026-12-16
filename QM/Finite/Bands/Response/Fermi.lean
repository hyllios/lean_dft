/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.ThermalPerturbation

/-!
# Static response weights for a Fermi band

Take the negative derivative convention for the susceptibility.
At a repeated energy the divided difference is the thermal slope.

## Main results

* `fermi_derivative` identifies the diagonal term.
* `insertion` relates the weight to an exponential insertion.
-/

namespace QM.Finite.Bands.Response

noncomputable section
open Matrix Real QM.Finite
open scoped Matrix.Norms.L2Operator

variable {β x y : ℝ}

def fermi (β x : ℝ) := (1+exp (β*x))⁻¹
def slope (β x : ℝ) := β*exp (β*x)/(1+exp (β*x))^2

def weight (β x y : ℝ) :=
  if x = y then slope β x else (fermi β x - fermi β y)/(y-x)

theorem fermi_derivative (β x : ℝ) : HasDerivAt (fermi β) (-slope β x) x := by
  have hh := ((((hasDerivAt_id' x).const_mul β).exp).const_add 1).inv
    (by positivity)
  convert hh using 1
  · rfl
  unfold slope
  ring

lemma complement (β x : ℝ) : fermi β (-x) = 1-fermi β x := by
  rw [fermi,fermi,mul_neg,exp_neg]
  field_simp
  ring

lemma even_slope (β x : ℝ) : slope β (-x) = slope β x := by
  rw [slope,slope,mul_neg,exp_neg]
  field_simp
  ring

lemma swap (β x y : ℝ) : weight β x y = weight β y x := by
  by_cases he : x = y
  · rw [he]
  simp only [weight,ite_eq_right he,ite_eq_right (Ne.symm he)]
  rw [← neg_sub x y,← neg_sub (fermi β y),neg_div_neg_eq]

lemma mirror (β x y : ℝ) : weight β (-x) (-y) = weight β x y := by
  by_cases he : x = y
  · simp [he,weight,even_slope]
  simp only [weight,neg_inj,ite_eq_right he,complement]
  rw [show 1-fermi β x-(1-fermi β y) = -(fermi β x-fermi β y) by ring,
    show -y - -x = -(y-x) by ring,neg_div_neg_eq]

theorem insertion (β x y : ℝ) :
    fermi β x * thermalWeight (-β) x y * fermi β y = -weight β x y := by
  by_cases he : x = y
  · subst y
    simp only [fermi,thermalWeight,weight,slope,↓reduceIte,neg_neg]
    field_simp
  · simp only [thermalWeight,weight,ite_eq_right he,neg_neg,fermi]
    have hn := sub_ne_zero.mpr (Ne.symm he)
    field_simp
    ring

end

end QM.Finite.Bands.Response
