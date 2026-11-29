/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import ForMathlib.Analysis.ODE.EnergyBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integral energy comparison at zero initial data

## Main results

* `integral_energy_zero` is the integral Grönwall step for an absolutely continuous energy.
-/

namespace ForMathlib

open Set Filter MeasureTheory Topology
open scoped Interval

/-- A nonnegative energy with zero initial value and integrable rate bounded by a
constant times that energy vanishes everywhere on the interval. -/
theorem integral_energy_zero {E P : ℝ → ℝ} {T C : ℝ} (hT : 0 ≤ T)
    (hi : IntervalIntegrable P volume 0 T)
    (hE : ∀ t ∈ Icc 0 T, E t = ∫ s in (0 : ℝ)..t, P s)
    (hn : ∀ t ∈ Icc 0 T, 0 ≤ E t) (hle : ∀ t ∈ Icc 0 T, P t ≤ C * E t) :
    ∀ t ∈ Icc 0 T, E t = 0 := by
  have hc : ContinuousOn E (Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := T)
      (f := P)
      (by rw [uIcc_of_le hT]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hi)
    rw [uIcc_of_le hT] at h
    exact h.congr hE
  let K (t : ℝ) := ∫ s in (0 : ℝ)..t, E s
  have hKi t (ht : t ∈ Icc 0 T) :=
    (hc.mono (Icc_subset_Icc (a₂ := 0) le_rfl ht.2)).intervalIntegrable_of_Icc ht.1 (μ := volume)
  have hEK t (ht : t ∈ Icc 0 T) : E t ≤ C * K t := by
    dsimp only [K]
    rw [hE t ht, ← intervalIntegral.integral_const_mul]
    have hPi := hi.mono_set (c := 0) (d := t) (by
      rw [uIcc_of_le hT, uIcc_of_le ht.1]
      exact Icc_subset_Icc le_rfl ht.2)
    exact intervalIntegral.integral_mono_on ht.1 hPi ((hKi t ht).const_mul C)
      fun s hs => hle s ⟨hs.1, hs.2.trans ht.2⟩
  have hKc : ContinuousOn K (Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := T)
      (f := E) (by rw [uIcc_of_le hT]; exact hc.integrableOn_Icc)
    rwa [uIcc_of_le hT] at h
  have hKd (t : ℝ) (ht : t ∈ Ico 0 T) : HasDerivWithinAt K (E t) (Ici t) t := by
    have hm : Icc 0 T ∈ 𝓝[>] t := mem_of_superset (Ioo_mem_nhdsGT ht.2)
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc ht.1 le_rfl))
    exact intervalIntegral.integral_hasDerivWithinAt_right (hKi t (Ico_subset_Icc_self ht))
      ((hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t).filter_mono
        (nhdsWithin_le_of_mem hm)) ((hc t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin hm)
  have hK0 := eq_zero_of_deriv_le_mul hKc hKd
    (fun t ht => hEK t (Ico_subset_Icc_self ht))
    (fun t ht => intervalIntegral.integral_nonneg ht.1 fun s hs => hn s ⟨hs.1, hs.2.trans ht.2⟩)
    intervalIntegral.integral_same
  intro t ht
  have := hEK t ht
  rw [hK0 t ht, mul_zero] at this
  exact le_antisymm this (hn t ht)

end ForMathlib
