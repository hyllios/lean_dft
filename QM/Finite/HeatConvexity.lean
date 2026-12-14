/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.HeatFluctuation

/-!
# Convexity of thermal quadratic forms

## Main results

* `duhamel_mid` gives convexity under averaging of diagonal observables.
* `gap_mid` does the same for the equal-time excess when all heat
  kernels at nonnegative times are entrywise nonnegative.
-/
namespace QM.Finite.HeatTrace
open Matrix NormedSpace Finset
open scoped Matrix.Norms.Operator
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (f g : ι → ℝ)

def excess := (∑ i, f i ^ 2 * exp A i i) - duhamel A f

lemma duhamel_nonneg (ha : A.IsSymm) : 0 ≤ duhamel A f := by
  apply intervalIntegral.integral_nonneg zero_le_one
  intro t _
  let F := heat A (t/2) * diagonal f * heat A ((1-t)/2)
  have he : trace (Fᵀ * F) = inserted A A f t := by
    unfold F inserted
    rw [Matrix.transpose_mul, Matrix.transpose_mul, symmetric _ ha, symmetric _ ha,
      show (diagonal f)ᵀ = diagonal f from (isSymm_diagonal _).eq]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (heat A (t/2)), semigroup, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
    rw [semigroup]
    ring_nf
  rw [← he]
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, transpose_apply]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _

lemma excess_nonneg (hp : ∀ t : ℝ, 0 ≤ t → ∀ i j, 0 ≤ heat A t i j) :
    0 ≤ excess A f := by
  rw [excess, duhamel_gap]
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro t ht
  exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (sq_nonneg _) (mul_nonneg (hp t ht.1 i j) (hp (1-t) (by linarith [ht.2]) j i))

private lemma duhamel_add :
    4 * duhamel A (fun i => (f i + g i)/2) + duhamel A (fun i => f i - g i) =
    2 * (duhamel A f + duhamel A g) := by
  have hc := inserted_continuous A
  unfold duhamel
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
    (((hc _).intervalIntegrable _ _).const_mul _) ((hc _).intervalIntegrable _ _),
    ← intervalIntegral.integral_add ((hc f).intervalIntegrable _ _) ((hc g).intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [inserted, Matrix.trace, diag_apply, Matrix.mul_apply, diagonal_apply,
    ite_mul, mul_ite, mul_zero, zero_mul, sum_ite_eq, sum_ite_eq', mem_univ, ite_true,
    Finset.mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem duhamel_mid (ha : A.IsSymm) : duhamel A (fun i => (f i + g i)/2) ≤
    (duhamel A f + duhamel A g)/2 := by
  linarith only [duhamel_add A f g, duhamel_nonneg A (fun i => f i - g i) ha]

theorem gap_mid (hp : ∀ t : ℝ, 0 ≤ t → ∀ i j, 0 ≤ heat A t i j) :
    excess A (fun i => (f i + g i)/2) ≤ (excess A f + excess A g)/2 := by
  have he : 4 * (∑ i, ((f i + g i)/2)^2 * exp A i i) +
      (∑ i, (f i - g i)^2 * exp A i i) =
      2 * ((∑ i, f i^2 * exp A i i) + (∑ i, g i^2 * exp A i i)) := by
    simp only [Finset.mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have hh := excess_nonneg A (fun i => f i - g i) hp
  unfold excess at hh ⊢
  linarith only [he, hh, duhamel_add A f g]

end
end QM.Finite.HeatTrace
