/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Cauchy–Schwarz for real integrals

## Main results

* `MeasureTheory.integral_abs_mul_le_sqrt`: `∫ |a b| ≤ √(∫ a²) √(∫ b²)` for `a, b ∈ L²`.
-/

namespace MeasureTheory

/-- **Cauchy–Schwarz**: `∫ |a b| ≤ √(∫ a²) √(∫ b²)` for `a, b ∈ L²(μ)`. -/
theorem integral_abs_mul_le_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : α → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    ∫ x, |a x * b x| ∂μ ≤ √(∫ x, a x ^ 2 ∂μ) * √(∫ x, b x ^ 2 ∂μ) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (f := fun x => |a x|) (g := fun x => |b x|)
    (ae_of_all _ fun x => abs_nonneg _) (ae_of_all _ fun x => abs_nonneg _)
    (by rw [ENNReal.ofReal_ofNat]; exact ha.abs) (by rw [ENNReal.ofReal_ofNat]; exact hb.abs)
  have e1 : (∫ x, |a x| ^ (2 : ℝ) ∂μ) = ∫ x, a x ^ 2 ∂μ := by
    congr 1; funext x; rw [Real.rpow_two, sq_abs]
  have e2 : (∫ x, |b x| ^ (2 : ℝ) ∂μ) = ∫ x, b x ^ 2 ∂μ := by
    congr 1; funext x; rw [Real.rpow_two, sq_abs]
  rw [e1, e2, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  calc ∫ x, |a x * b x| ∂μ = ∫ x, |a x| * |b x| ∂μ := by congr 1; funext x; rw [abs_mul]
    _ ≤ _ := h

end MeasureTheory
