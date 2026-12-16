/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.General.Inversion.Dissociation.Stencil

/-!
# Exact excess over the two local plateaus

Rationalizing each root avoids a subtraction of nearly
equal terms. The divided exponential is regular at zero.

## Main results

* `strict` detects the wall for any positive spacing.
* `split` separates the step and the two half-wall contributions.
-/

namespace DFT.Continuum.General.Inversion.Dissociation

noncomputable section
open Real Filter Topology

namespace Mesh

variable {α β p h x : ℝ}

def secant (k : ℝ) := dslope (fun t : ℝ => exp (k*t)) 0

def plateau (k h : ℝ) := secant k h ^ 2 / (2*exp (k*h))

def extra (α β p h : ℝ) :=
  p*(1-p)*(secant (-α) h - secant β h)^2 / (2*(ratio α β p h + average α β p h))

lemma mean_step (α β p h : ℝ) :
    (average α β p h + average α β p (-h)-2)/(2*h^2) = p*flat α h+(1-p)*flat β h := by
  simp only [flat,average,cosh_eq,mul_neg,neg_mul,neg_neg]
  ring

theorem strict (hp : p ∈ Set.Ioo (0 : ℝ) 1) (ha : 0 < α) (hb : 0 < β) (hh : 0 < h) :
    p*flat α h+(1-p)*flat β h < stencil α β p h := by
  rw [← mean_step,stencil]
  exact div_lt_div_of_pos_right (sub_lt_sub_right (add_lt_add
    (excess hp ha hb hh.ne') (excess hp ha hb (neg_ne_zero.mpr hh.ne'))) _) (by positivity)

theorem endpoints (α β h : ℝ) :
    stencil α β 0 h = flat β h ∧ stencil α β 1 h = flat α h := by
  have he (k : ℝ) : √(exp k ^ 2) = exp k := sqrt_sq (exp_pos k).le
  constructor <;> simp only [stencil,ratio,flat,zero_mul,one_mul,sub_zero,sub_self,
    zero_add,add_zero,he,cosh_eq,mul_neg,neg_mul,neg_neg] <;> ring

lemma secant_eq (k : ℝ) (hh : h ≠ 0) : secant k h = (exp (k*h)-1)/h := by
  simp [secant,dslope_of_ne _ hh,slope_def_field]

lemma plateau_eq (k : ℝ) (hh : h ≠ 0) : plateau k h = flat k h := by
  rw [plateau,secant_eq k hh,flat,cosh_eq,exp_neg]
  field_simp
  ring

lemma extra_eq (α β : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hh : h ≠ 0) :
    extra α β p h = (ratio α β p h - average α β p h)/(2*h^2) := by
  have hn : 0 < ratio α β p h + average α β p h :=
    add_pos_of_nonneg_of_pos (sqrt_nonneg _) (average_pos hp α β h)
  rw [extra,secant_eq _ hh,secant_eq _ hh,← sub_div,sub_sub_sub_cancel_right]
  field_simp
  have he := variance hp α β h
  rw [neg_mul,mul_comm β] at he
  linear_combination -he

theorem split (α β : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hh : h ≠ 0) :
    stencil α β p h = p*plateau α h + (1-p)*plateau β h +
      extra α β p h + extra α β p (-h) := by
  rw [plateau_eq α hh,plateau_eq β hh,← mean_step,extra_eq α β hp hh,
    extra_eq α β hp (neg_ne_zero.mpr hh),neg_sq,stencil]
  ring

end Mesh

end

end DFT.Continuum.General.Inversion.Dissociation
