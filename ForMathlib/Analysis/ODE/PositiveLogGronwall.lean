/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Grönwall for a positive scalar quantity and an integrable coefficient

## Main results

* `positive_integral_gronwall` integrates the differential inequality after taking a logarithm.
-/

namespace ForMathlib

open Set MeasureTheory

/-- A strictly positive differentiable function obeying `G′ ≤ a G` is
controlled by the exponential of the integral of its coefficient. -/
theorem positive_integral_gronwall {G g a : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hp : ∀ u ∈ Icc 0 t, 0 < G u)
    (hd : ∀ u ∈ Icc 0 t, HasDerivWithinAt G (g u) (Icc 0 t) u)
    (hb : ∀ u ∈ Icc 0 t, g u ≤ a u * G u)
    (hi : IntervalIntegrable a volume 0 t) :
    G t ≤ G 0 * Real.exp (∫ u in (0 : ℝ)..t, a u) := by
  have hl u (hu : u ∈ Icc 0 t) := (hd u hu).log (hp u hu).ne'
  have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le ht
    (fun u hu => (hl u hu).continuousWithinAt)
    (fun u hu => ((hl u (Ioo_subset_Icc_self hu)).hasDerivAt
      (Icc_mem_nhds hu.1 hu.2)).hasDerivWithinAt)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp hi)
    (fun u hu => (div_le_iff₀ (hp u (Ioo_subset_Icc_self hu))).mpr (hb u (Ioo_subset_Icc_self hu)))
  have he := Real.exp_le_exp.mpr (sub_le_iff_le_add.mp h)
  rw [Real.exp_add, Real.exp_log (hp _ ⟨ht,le_rfl⟩), Real.exp_log (hp _ ⟨le_rfl,ht⟩),
    mul_comm] at he
  exact he

end ForMathlib
