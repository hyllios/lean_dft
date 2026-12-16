/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Bands.Response.Fermi
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Uniform estimates for the Fermi divided difference

On the positive half-axis a secant lies between the two
thermal slopes. Near zero the global bound is proportional
to inverse temperature. Away from zero a second moment
bound controls the tails even when the mesh is changing.

## Main results

* `secant` bounds a response weight on the positive half-axis.
* `moment` bounds the energy-squared weighted slope.
-/

namespace QM.Finite.Bands.Response

noncomputable section
open Matrix Real QM.Finite
open scoped Matrix.Norms.L2Operator

variable {β x y : ℝ}

lemma positive (hb : 0 < β) (x : ℝ) : 0 < slope β x := by unfold slope; positivity

lemma peak (hb : 0 < β) (x : ℝ) : slope β x ≤ β/4 := by
  rw [slope,div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_nonneg hb.le (sq_nonneg (1-exp (β*x)))]

lemma decreasing (hb : 0 < β) (hx : 0 ≤ x) (hxy : x ≤ y) : slope β y ≤ slope β x := by
  have he := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy hb.le)
  have ho : 1 ≤ exp (β*x) := one_le_exp (by positivity)
  have hm := mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le
    ho (ho.trans he)))
  rw [slope,slope,div_le_div_iff₀ (by positivity) (by positivity)]
  linear_combination β * hm

lemma middle (hxy : x < y) (β : ℝ) :
    ∃ z, x < z ∧ z < y ∧ weight β x y = slope β z := by
  have h : Continuous (fermi β) := continuous_iff_continuousAt.mpr fun t =>
    (fermi_derivative β t).continuousAt
  obtain ⟨z,⟨hl,hr⟩,he⟩ := exists_hasDerivAt_eq_slope (fermi β) (fun t => -slope β t)
    hxy h.continuousOn (fun t _ => fermi_derivative β t)
  refine ⟨z,hl,hr,?_⟩
  rw [weight,ite_eq_right hxy.ne,← neg_sub (fermi β y),neg_div,← he,neg_neg]

theorem secant (hb : 0 < β) (hx : 0 ≤ x) (hxy : x ≤ y) :
    slope β y ≤ weight β x y ∧ weight β x y ≤ slope β x := by
  rcases hxy.eq_or_lt with he|hl
  · simp [he,weight]
  obtain ⟨z,hz,hz',hh⟩ := middle hl β
  rw [hh]
  exact ⟨decreasing hb (hx.trans hz.le) hz'.le,decreasing hb hx hz.le⟩

lemma crossing (hb : 0 < β) (hx : 0 < x) :
    slope β x ≤ weight β (-x) x ∧ weight β (-x) x ≤ β/4 := by
  obtain ⟨z,hl,hr,he⟩ := middle (show -x < x by linarith) β
  rw [he]
  refine ⟨?_,peak hb z⟩
  rcases le_total 0 z with hz|hz
  · exact decreasing hb hz hr.le
  rw [← even_slope β z]
  exact decreasing hb (by linarith) (by linarith)

theorem moment (hb : 0 < β) (hx : 0 ≤ x) : x^2*slope β x ≤ 4/β := by
  have hs : (β*x/2)^2 ≤ exp (β*x) := by
    calc
      _ ≤ exp (β*x/2)^2 := pow_le_pow_left₀ (by positivity)
        (by linarith [add_one_le_exp (β*x/2)]) _
      _ = _ := by rw [sq,← exp_add,add_halves]
  rw [slope,← mul_div_assoc,div_le_div_iff₀ (by positivity) hb]
  nlinarith [mul_le_mul_of_nonneg_right hs (exp_pos (β*x)).le,exp_pos (β*x)]

end

end QM.Finite.Bands.Response
