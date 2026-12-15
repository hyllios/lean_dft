/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.General.Recovery.Limit

/-! # Nonempty quantum and classical domains from normalization -/

open MeasureTheory QM.ManyBody.CoordinateScaling
open Set Filter Finset
open scoped Topology

namespace DFT.Continuum.General.Scaling.Recovery
noncomputable section

variable {d : ℕ} {ρ φ : Site d → ℝ}

private def firstAxis (hd : 0 < d) : Axis d where
  f := ContinuousLinearMap.proj ⟨0, hd⟩
  ne := by
    intro he
    have hh := DFunLike.congr_fun he (fun _ ↦ (1 : ℝ))
    exact one_ne_zero hh
  bound x y := by
    rw [← map_sub, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (WithLp.toLp 2 (x - y)) ⟨0, hd⟩

/-- Starting with the independent matrix suffices to obtain a trial. -/
theorem admissible (hd : 0 < d) (hl : LocallyLipschitz φ) (hk : HasCompactSupport φ)
    (hρ : ∀ x, ρ x = 2 * φ x ^ 2) (hn : ∫ x, φ x ^ 2 = 1) :
    Nonempty (Two ρ) ∧ Nonempty (Plan ρ) := by
  let _ : IsProbabilityMeasure (marginal φ) := by
    constructor
    rw [marginal_apply hl.continuous hk hρ _ MeasurableSet.univ]
    simp [hρ, hn]
  let a := firstAxis hd
  obtain ⟨s, hs, hsl⟩ := a.slabs φ
  let h := s / 6
  have hh : 0 < h := by unfold h; positivity
  let r := h / 2
  have hr : 0 < r := half_pos hh
  obtain ⟨T⟩ := tiles hk hr
  have cheap := T.cheap a hh (half_lt_self hh)
    (by rw [show 12 * h = 2 * s by unfold h; ring]; exact hsl)
  have ht := T.total hl.continuous
  have hm (i : T.I) : 0 ≤ T.m i := integral_nonneg (T.qn i)
  have hc : Coupled T.m (fun i j ↦ T.m i * T.m j) := by
    refine ⟨fun i j ↦ mul_nonneg (hm i) (hm j), fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [← mul_sum, ht, mul_one]
    rw [← sum_mul, ht, one_mul]
  obtain ⟨B, hb, _, hp, hsym⟩ := hc.symmetric ht cheap (inv_pos.mpr hh)
    (fun _ _ ↦ (a.capped hh r _ _).1) (fun _ _ ↦ a.symm _ _ _ _)
  let L : Localized φ := ⟨r, hr, a, T, B, T.C a h, hb, hsym, fun i j x y hij hx hy ↦
    a.safe hh (T.near i x (mul_ne_zero_iff.mp hx).2)
      (T.near j y (mul_ne_zero_iff.mp hy).2) (hp i j hij)⟩
  obtain ⟨u, _⟩ := L.trial hl hk hρ
  exact ⟨⟨u⟩, ⟨trialPlan u⟩⟩


end
end DFT.Continuum.General.Scaling.Recovery
