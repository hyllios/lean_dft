/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Bounded fields representing real continuous functionals on L¹

## Main results

* `MeasureTheory.L1.exists_bounded_multiplier` represents each continuous functional by a field
  in L∞ using a strictly positive continuous L² weight and compactly supported approximations.
-/

open MeasureTheory Set Filter
namespace MeasureTheory
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [NormalSpace X] [R1Space X] [WeaklyLocallyCompactSpace X] {μ : Measure X} [μ.Regular]

/-- Every continuous real functional on L¹ is integration against an essentially bounded field
when the measure admits a continuous strictly positive L² weight. -/
theorem L1.exists_bounded_multiplier (L : (X →₁[μ] ℝ) →L[ℝ] ℝ) {w : X → ℝ}
    (hc : Continuous w) (hp : ∀ x, 0 < w x) (hw : MemLp w 2 μ) :
    ∃ v : Lp ℝ ⊤ μ, ∀ f, L f = ∫ x, v x * f x ∂μ := by
  let B := ContinuousLinearMap.mul ℝ ℝ
  let M := B.holderL μ 2 2 1 (hw.toLp w)
  let g := (InnerProductSpace.toDual ℝ (X →₂[μ] ℝ)).symm (L.comp M)
  have hM (y : X →₂[μ] ℝ) : ⇑(M y) =ᵐ[μ] fun x => w x * y x :=
    (B.coeFn_holder (hw.toLp w) y).trans ((hw.coeFn_toLp).mono fun x hx => by simp [hx, B])
  have hg (y : X →₂[μ] ℝ) : L (M y) = ∫ x, g x * y x ∂μ := by
    change (L.comp M) y = _
    rw [← InnerProductSpace.toDual_symm_apply, L2.inner_def]
    simp [g, mul_comm, RCLike.inner_apply]
  have hw2 := (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mp hw
  have hgw : Integrable (fun x => g x * w x) μ := (Lp.memLp g).integrable_mul hw
  have htest (s : Set X) (hs : MeasurableSet s) :
      |∫ x in s, g x * w x ∂μ| ≤ ‖L‖ * ∫ x in s, w x ^ 2 ∂μ := by
    let y := (hw.indicator hs.nullMeasurableSet).toLp (s.indicator w)
    have hmy : ⇑(M y) =ᵐ[μ] s.indicator (fun x => w x ^ 2) := by
      filter_upwards [hM y, (hw.indicator hs.nullMeasurableSet).coeFn_toLp] with x hx hy
      change y x = _ at hy
      rw [hx, hy]
      by_cases h : x ∈ s <;> simp [h, pow_two]
    have hval : L (M y) = ∫ x in s, g x * w x ∂μ := by
      rw [hg, ← integral_indicator hs]
      apply integral_congr_ae
      filter_upwards [(hw.indicator hs.nullMeasurableSet).coeFn_toLp] with x hx
      change g x * (hw.indicator hs.nullMeasurableSet).toLp _ x = _
      rw [hx]
      by_cases h : x ∈ s <;> simp [h]
    have hn : ‖M y‖ = ∫ x in s, w x ^ 2 ∂μ := by
      rw [L1.norm_eq_integral_norm, ← integral_indicator hs]
      exact integral_congr_ae (hmy.mono fun x hx => by
        by_cases h : x ∈ s <;> simp [hx, h, Real.norm_eq_abs])
    simpa only [Real.norm_eq_abs, hval, hn] using L.le_opNorm (M y)
  let k := fun x => ‖L‖ * w x ^ 2
  have hk : Integrable k μ := hw2.const_mul _
  have hub : (fun x => g x * w x) ≤ᵐ[μ] k := by
    apply ae_le_of_forall_setIntegral_le hgw hk
    intro s hs _
    simpa [k, integral_const_mul] using (abs_le.mp (htest s hs)).2
  have hlb : (fun x => -(g x * w x)) ≤ᵐ[μ] k := by
    apply ae_le_of_forall_setIntegral_le hgw.neg hk
    intro s hs _
    change (∫ x in s, -(g x * w x) ∂μ) ≤ _
    rw [show (∫ x in s, -(g x * w x) ∂μ) = -(∫ x in s, g x * w x ∂μ) from
      MeasureTheory.integral_neg (fun x => g x * w x)]
    simpa [k, integral_const_mul] using neg_le.mp (abs_le.mp (htest s hs)).1
  let v := fun x => g x / w x
  have hv : MemLp v ⊤ μ := by
    apply memLp_top_of_bound (f := v) (by exact ((Lp.aestronglyMeasurable g).aemeasurable.div hc.aemeasurable).aestronglyMeasurable) ‖L‖
    filter_upwards [hub, hlb] with x hu hl
    change g x * w x ≤ ‖L‖ * w x ^ 2 at hu
    change -(g x * w x) ≤ ‖L‖ * w x ^ 2 at hl
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · apply (le_div_iff₀ (hp x)).mpr
      apply le_of_mul_le_mul_right _ (hp x)
      nlinarith
    · apply (div_le_iff₀ (hp x)).mpr
      apply le_of_mul_le_mul_right _ (hp x)
      nlinarith
  let V := hv.toLp v
  let P := B.lpPairing μ ⊤ 1 V
  have hP (f : X →₁[μ] ℝ) : P f = ∫ x, V x * f x ∂μ := B.lpPairing_eq_integral V f
  have agree (y : X →₂[μ] ℝ) : L (M y) = P (M y) := by
    rw [hg, hP]
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp, hM y] with x hx hy
    change g x * y x = hv.toLp v x * M y x
    rw [hx, hy]
    dsimp [v]
    field_simp [(hp x).ne']
  have dense : DenseRange M := by
    intro f
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨q, hq, hd, hc', hi⟩ := (L1.integrable_coeFn f).exists_hasCompactSupport_integral_sub_le
      (half_pos hε)
    have hy : MemLp (fun x => q x / w x) 2 μ :=
      (hc'.div hc (fun x => (hp x).ne')).memLp_of_hasCompactSupport (by
        change HasCompactSupport (q / w)
        rw [div_eq_mul_inv]
        exact hq.mul_right)
    let y := hy.toLp _
    refine ⟨M y, ⟨y, rfl⟩, ?_⟩
    rw [L1.dist_eq_integral_dist]
    have he : ∫ x, dist (f x) (M y x) ∂μ = ∫ x, ‖f x - q x‖ ∂μ := by
      apply integral_congr_ae
      filter_upwards [hM y, hy.coeFn_toLp] with x hx hy'
      rw [hx, show y x = _ from hy', dist_eq_norm]
      field_simp [(hp x).ne']
    exact he ▸ hd.trans_lt (half_lt_self hε)
  have heq := dense.equalizer L.continuous P.continuous (funext agree)
  exact ⟨V, fun f => (congrFun heq f).trans (hP f)⟩

end MeasureTheory
