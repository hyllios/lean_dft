/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Schur's test for a nonnegative matrix on finitely supported inputs -/

namespace ForMathlib

/-- Uniform weighted row and column sums give the squared ℓ² bound with constant A B. -/
theorem schur_finite_input {ι κ : Type*} (K : κ → ι → ℝ) (hK : ∀ i j, 0 ≤ K i j)
    (u : ι → ℝ) (v : κ → ℝ) (hu : ∀ j, 0 < u j) (hv : ∀ i, 0 < v i)
    {A B : ℝ} (hA : 0 ≤ A)
    (row : ∀ i (F : Finset ι), (∑ j ∈ F, K i j * u j) ≤ A * v i)
    (col : ∀ j (G : Finset κ), (∑ i ∈ G, K i j * v i) ≤ B * u j)
    (F : Finset ι) (x : ι → ℝ) :
    Summable (fun i => (∑ j ∈ F, K i j * x j) ^ 2) ∧
      (∑' i, (∑ j ∈ F, K i j * x j) ^ 2) ≤ A * B * ∑ j ∈ F, x j ^ 2 := by
  classical
  let y j := x j ^ 2 / u j
  have hy j : 0 ≤ y j := div_nonneg (sq_nonneg _) (hu j).le
  have bound (i) : (∑ j ∈ F, K i j * x j) ^ 2 ≤
      A * ∑ j ∈ F, (K i j * v i) * y j := by
    have cs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul F
      (r := fun j => K i j * x j) (f := fun j => K i j * u j) (g := fun j => K i j * y j)
      (fun j _ => mul_nonneg (hK i j) (hu j).le) (fun j _ => mul_nonneg (hK i j) (hy j))
      (fun j _ => le_of_eq (by dsimp [y]; field_simp [(hu j).ne']))
    calc _ ≤ _ := cs
         _ ≤ (A * v i) * ∑ j ∈ F, K i j * y j :=
           mul_le_mul_of_nonneg_right (row i F) (Finset.sum_nonneg fun j _ => mul_nonneg (hK i j) (hy j))
         _ = _ := by simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
  have allBounds (G : Finset κ) :
      ∑ i ∈ G, (∑ j ∈ F, K i j * x j) ^ 2 ≤ A * B * ∑ j ∈ F, x j ^ 2 := by
    calc _ ≤ ∑ i ∈ G, A * ∑ j ∈ F, (K i j * v i) * y j := Finset.sum_le_sum fun i _ => bound i
         _ = A * ∑ j ∈ F, (∑ i ∈ G, K i j * v i) * y j := by
           rw [← Finset.mul_sum, Finset.sum_comm]; simp only [Finset.sum_mul]
         _ ≤ A * ∑ j ∈ F, (B * u j) * y j := by
           apply mul_le_mul_of_nonneg_left _ hA
           exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (col j G) (hy j)
         _ = _ := by
           rw [mul_assoc]
           congr 1
           rw [Finset.mul_sum]
           apply Finset.sum_congr rfl
           intro j _
           dsimp [y]
           field_simp [(hu j).ne']
  exact ⟨summable_of_sum_le (fun _ => sq_nonneg _) allBounds,
    Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) allBounds⟩

end ForMathlib
