/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.HeatTrace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Imaginary-time fluctuations of diagonal observables

## Main results

* `displacement_le` bounds the squared displacement between two times
  by the exchange flux times their separation.
* `duhamel_bound` bounds the difference between the equal-time and
  Duhamel second moments by one eighth of this flux.
-/
namespace QM.Finite.HeatTrace
open Matrix NormedSpace Finset
open scoped Matrix.Norms.Operator
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (f : ι → ℝ)

def displacement (t : ℝ) :=
  ∑ i, ∑ j, (f i - f j)^2 * (heat A t i j * heat A (1-t) j i)

def flux := ∑ i, ∑ j, (f i - f j)^2 * (A i j * exp A j i)

lemma displacement_eq (t : ℝ) : displacement A f t =
    2 * ((∑ i, f i ^ 2 * exp A i i) - inserted A A f t) := by
  have hh (s u : ℝ) (h : s+u=1) :
      ∑ i, ∑ j, f i ^ 2 * (heat A s i j * heat A u j i) =
      ∑ i, f i ^ 2 * exp A i i := by
    simp only [← Finset.mul_sum, ← Matrix.mul_apply, semigroup, h]
    simp [heat]
  have hr : ∑ i, ∑ j, f j ^ 2 * (heat A t i j * heat A (1-t) j i) =
      ∑ i, f i ^ 2 * exp A i i := by
    rw [sum_comm]
    simp_rw [mul_comm (heat A t _ _)]
    exact hh _ _ (by ring)
  rw [show ∀ x y : ℝ, 2 * (x-y) = x+x-2*y by intros; ring]
  conv_rhs =>
    lhs
    lhs
    rw [← hh t (1-t) (by ring)]
  conv_rhs => lhs; rhs; rw [← hr]
  simp only [displacement, inserted, Matrix.trace, diag_apply, Matrix.mul_apply,
    diagonal_apply, ite_mul, mul_ite, mul_zero, zero_mul, sum_ite_eq, sum_ite_eq',
    mem_univ, ite_true, Finset.mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma displacement_zero : displacement A f 0 = 0 := by
  simp [displacement, heat, Matrix.one_apply, ite_mul, mul_ite]

lemma displacement_deriv : HasDerivAt (displacement A f) (flux A f) 0 := by
  unfold displacement flux
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  have h := (heat_pair_deriv A A i j).const_mul ((f i-f j)^2)
  by_cases he : i = j
  · subst j
    simpa using h
  · simpa [Matrix.one_apply, he] using h

theorem displacement_le (ha : A.IsSymm) (t : ℝ) :
    displacement A f t ≤ t * flux A f := by
  have hd : HasDerivAt (fun u => -displacement A f (t*u)) (-(flux A f * t)) 0 := by
    have hh : HasDerivAt (displacement A f) (flux A f) (t * 0) := by
      rw [mul_zero]
      exact displacement_deriv _ _
    simpa only [mul_one] using! (hh.comp 0 ((hasDerivAt_id' (0 : ℝ)).const_mul t)).neg
  have hm (u : ℝ) : 2 * -displacement A f (t*(u/2)) ≤
      -displacement A f (t*0) + -displacement A f (t*u) := by
    simp only [mul_zero, ← mul_div_assoc, displacement_eq]
    linarith only [inserted_mid A A ha ha f (t*u)]
  have he := dyadic_tangent hd hm
  simp only [mul_zero, mul_one, displacement_zero] at he
  linarith

lemma displacement_continuous : Continuous (displacement A f) := by
  have hc : Continuous (exp : Matrix ι ι ℝ → Matrix ι ι ℝ) :=
    continuous_iff_continuousAt.2 fun x => (exp_analytic (𝕂 := ℝ) x).continuousAt
  have he (i j : ι) : Continuous (fun t => heat A t i j) :=
    (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.continuous.comp
      (hc.comp (continuous_id.smul continuous_const))
  unfold displacement
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul ((he i j).mul ((he j i).comp (continuous_const.sub continuous_id)))

lemma inserted_continuous : Continuous (inserted A A f) := by
  have hu : inserted A A f = fun t =>
      (∑ i, f i ^ 2 * exp A i i) - displacement A f t / 2 := by
    ext t
    rw [displacement_eq]
    ring
  rw [hu]
  exact continuous_const.sub ((displacement_continuous A f).div_const _)

/-- Unnormalised Duhamel second moment. -/
def duhamel := ∫ t in (0:ℝ)..1, inserted A A f t

lemma duhamel_gap : (∑ i, f i ^ 2 * exp A i i) - duhamel A f =
    ∫ t in (0:ℝ)..(1/2), displacement A f t := by
  have he (t : ℝ) : displacement A f (1-t) = displacement A f t := by
    unfold displacement
    rw [sub_sub_cancel, sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [sub_sq_comm, mul_comm (heat A (1-t) _ _)]
  have hs : (∫ t in (0:ℝ)..(1/2), displacement A f t) =
      ∫ t in (1/2:ℝ)..1, displacement A f t := by
    simpa only [he, show (1:ℝ)-1/2=1/2 by norm_num, sub_zero] using
      intervalIntegral.integral_comp_sub_left (displacement A f) (a := 0) (b := 1/2) 1
  have hc := displacement_continuous A f
  have hd := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 (1/2)) (hc.intervalIntegrable (1/2) 1)
  have hi := inserted_continuous A f
  have hh : (∫ t in (0:ℝ)..1, displacement A f t) =
      2 * ((∑ i, f i ^ 2 * exp A i i) - duhamel A f) := by
    simp_rw [displacement_eq]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (intervalIntegrable_const) (hi.intervalIntegrable 0 1), intervalIntegral.integral_const,
      sub_zero, one_smul]
    rfl
  linarith only [hs,hd,hh]

theorem duhamel_bound (ha : A.IsSymm) :
    (∑ i, f i ^ 2 * exp A i i) - duhamel A f ≤ flux A f / 8 := by
  rw [duhamel_gap]
  have hc : Continuous (fun t => t * flux A f) := continuous_id.mul continuous_const
  refine (intervalIntegral.integral_mono_on (by norm_num)
    ((displacement_continuous A f).intervalIntegrable _ _)
    (hc.intervalIntegrable _ _) (fun t _ => displacement_le A f ha t)).trans_eq ?_
  rw [intervalIntegral.integral_mul_const, integral_id]
  ring

end
end QM.Finite.HeatTrace
