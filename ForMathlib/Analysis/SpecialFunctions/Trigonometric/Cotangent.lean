/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# Symmetric integer sums of simple poles

## Main results

* `Complex.tendsto_sum_Ico_inv_sub_int` expresses the cotangent expansion on half-open
  integer intervals. The missing right endpoint tends to zero.
-/

open Filter Topology

namespace Complex

private lemma sum_Ico_inv_sub_int (x : ℂ) (N : ℕ) :
    ∑ n ∈ Finset.Ico (-(N : ℤ)) N, (x - n)⁻¹ =
      x⁻¹ + ∑ j ∈ Finset.range N, cotTerm x j - (x - N)⁻¹ := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hset : Finset.Ico (-(N.succ : ℤ)) N.succ =
        insert (-(N.succ : ℤ)) (insert (N : ℤ) (Finset.Ico (-(N : ℤ)) N)) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_insert, Nat.cast_succ]
      omega
    rw [hset, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih,
      Finset.sum_range_succ]
    simp only [Int.cast_neg, Int.cast_natCast, Nat.cast_succ, Int.cast_add, Int.cast_one,
      sub_neg_eq_add, cotTerm, one_div]
    abel

/-- Partial sums of the cotangent expansion over the integers in `[-N,N)`. -/
theorem tendsto_sum_Ico_inv_sub_int {x : ℂ} (hx : x ∈ integerComplement) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.Ico (-(N : ℤ)) N, (x - n)⁻¹)
      atTop (𝓝 (Real.pi * cot (Real.pi * x))) := by
  have ht : Tendsto (fun N : ℕ => (x - N)⁻¹) atTop (𝓝 0) := by
    apply tendsto_inv₀_cobounded.comp
    rw [← tendsto_norm_atTop_iff_cobounded]
    apply tendsto_atTop_mono (f := fun N : ℕ => (N : ℝ) - ‖x‖)
    · intro N
      simpa [norm_sub_rev] using norm_sub_norm_le (N : ℂ) x
    · exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h := ((tendsto_logDeriv_euler_cot_sub hx).const_add x⁻¹).sub ht
  rw [sub_zero, one_div, show x⁻¹ + (↑Real.pi * cot (↑Real.pi * x) - x⁻¹) =
    ↑Real.pi * cot (↑Real.pi * x) by abel] at h
  simpa only [sum_Ico_inv_sub_int] using h

end Complex
