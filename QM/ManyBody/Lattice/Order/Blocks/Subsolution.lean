/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.XXZThermal

/-!
# Local trace lower bounds from positive trial vectors

## Main results

* A pointwise lower bound on the action of a symmetric generator on
  a nonnegative vector bounds the heat trace on its support.
-/

namespace QM.ManyBody.XXZ.Blocks
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} {w : ι → ℝ} {u : ℝ}

private lemma half_step (ha : positiveOff A) (he : ∀ i, u * w i ≤ ∑ j, A i j * w j)
    (i : ι) :
    Real.exp (1 / 2 * u) * w i ≤ ∑ j, exp ((1 / 2 : ℝ) • A) i j * w j := by
  let L (t : ℝ) j := exp ((1 / 2 - t) • A) i j
  let F (t : ℝ) := (∑ j, L t j * w j) * Real.exp (t * u)
  let G (t : ℝ) := (∑ j, -(∑ k, L t k * A k j) * w j) * Real.exp (t * u) +
    (∑ j, L t j * w j) * (Real.exp (t * u) * u)
  have hd (t : ℝ) : HasDerivAt F (G t) t := by
    refine HasDerivAt.mul ?_ (((hasDerivAt_id' t).mul_const u).exp.congr_deriv (by ring))
    apply HasDerivAt.fun_sum
    intro j _
    apply HasDerivAt.mul_const
    have hh := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_exp_smul_const A (1/2-t)).scomp t ((hasDerivAt_id' t).const_sub (1/2)))
    simp only [neg_smul, one_smul] at hh
    exact hh
  have hm : AntitoneOn F (Set.Icc 0 (1/2)) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).hasDerivWithinAt)
    intro x hx
    have hp (k) : 0 ≤ L x k := heat_nonneg A ha (sub_nonneg.mpr (interior_subset hx).2) i k
    have hs := sum_le_sum (s := univ) (fun k _ => mul_le_mul_of_nonneg_left (he k) (hp k))
    simp only [Finset.mul_sum, ← mul_assoc, mul_right_comm (L x _) u] at hs
    have eq : (∑ j, -(∑ k, L x k * A k j) * w j) =
        -(∑ k, ∑ j, L x k * A k j * w j) := by
      simp only [neg_mul, sum_neg_distrib, Finset.sum_mul]
      rw [sum_comm]
    unfold G
    rw [eq]
    rw [← Finset.sum_mul] at hs
    linarith only [mul_le_mul_of_nonneg_right hs (Real.exp_pos (x * u)).le]
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have ht := hm (Set.left_mem_Icc.mpr hp) (Set.right_mem_Icc.mpr hp) hp
  simpa [F, L, Matrix.one_apply, ite_mul, mul_comm] using ht

theorem support_trace (ha : positiveOff A) (hs : A.IsSymm) (hw : ∀ i, 0 ≤ w i)
    (hn : ∃ i, 0 < w i) (he : ∀ i, u * w i ≤ ∑ j, A i j * w j)
    (S : Finset ι) (hS : ∀ i, 0 < w i → i ∈ S) :
    Real.exp u ≤ ∑ i ∈ S, exp A i i := by
  let v := ∑ j, w j ^ 2
  obtain ⟨j,hj⟩ := hn
  have hv : 0 < v := sum_pos' (fun i _ => sq_nonneg _) ⟨j, mem_univ _, by positivity⟩
  have hh (i : ι) : Real.exp u * w i ^ 2 ≤ exp A i i * v := by
    have ht := pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (hw i)) (half_step ha he i) 2
    rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add, show 1 / 2 * u + 1 / 2 * u = u by ring] at ht
    refine ht.trans ?_
    rw [heat_square A hs, ← show (∑ k, exp ((1/2 : ℝ) • A) i k ^ 2) =
        ∑ k, exp ((1/2 : ℝ) • A) i k * exp ((1/2 : ℝ) • A) i k by simp [sq]]
    exact sum_mul_sq_le_sq_mul_sq _ _ _
  have hs' : ∑ i ∈ S, w i ^ 2 = v := by
    apply sum_subset (subset_univ _)
    intro i _ hi
    rw [le_antisymm (le_of_not_gt (fun h => hi (hS i h))) (hw i)]
    norm_num
  have ht := sum_le_sum (s := S) fun i _ => hh i
  rw [← Finset.mul_sum, hs', ← Finset.sum_mul] at ht
  exact le_of_mul_le_mul_right ht hv

end
end QM.ManyBody.XXZ.Blocks
