/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import ForMathlib.Analysis.Sobolev.FirstDerivatives
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Compactly supported Lipschitz functions in the Fourier Sobolev space

## Main results

* `LipschitzWith.memSobolev_one_of_hasCompactSupport` embeds a real-valued
  spatial function in complex H¹ and identifies its distributional derivatives.
-/

open MeasureTheory Set SchwartzMap TemperedDistribution Metric
open scoped LineDeriv NNReal

/-- A compactly supported locally Lipschitz function on a proper normed space is globally Lipschitz. -/
theorem LocallyLipschitz.exists_lipschitzWith_of_hasCompactSupport {V W : Type*}
    [NormedAddCommGroup V] [ProperSpace V] [NormedAddCommGroup W] {f : V → W}
    (hc : LocallyLipschitz f) (hcomp : HasCompactSupport f) : ∃ K, LipschitzWith K f := by
  obtain ⟨r,hr⟩ := hcomp.isCompact.isBounded.subset_closedBall 0
  have zeroOutside (x : V) (hx : r < ‖x‖) : f x = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    exact hx.not_ge (by simpa [mem_closedBall,dist_zero_right] using hr h)
  let S := closedBall (0 : V) (r + 1)
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : V) (r + 1)) hc.locallyLipschitzOn
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuous hc.continuous
  let C := max K B.toNNReal
  have far (x y : V) (hx : x ∉ S) : dist (f x) (f y) ≤ (C : ℝ) * dist x y := by
    have hx' : r + 1 < ‖x‖ := by simpa [S, mem_closedBall, dist_zero_right] using hx
    have hx0 : f x = 0 := zeroOutside x (by linarith)
    rw [hx0, dist_zero_left]
    by_cases hy : r < ‖y‖
    · rw [show f y = 0 from zeroOutside y hy, norm_zero]
      positivity
    have hd : 1 ≤ dist x y := by linarith [norm_sub_norm_le x y, dist_eq_norm x y, not_lt.mp hy]
    exact (hB y).trans ((le_trans (Real.le_coe_toNNReal B) (by exact_mod_cast le_max_right K B.toNNReal)).trans
      (le_mul_of_one_le_right (by positivity : 0 ≤ (C : ℝ)) hd))
  refine ⟨C, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · exact (hK.dist_le_mul x hx y hy).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast le_max_left K B.toNNReal) dist_nonneg)
    · simpa only [dist_comm] using far y x hy
  · exact far x y hx

namespace LipschitzWith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {f : E → ℝ} {K : ℝ≥0}

theorem memLp_directional_fderiv (h : LipschitzWith K f) (hc : HasCompactSupport f) (v : E) :
    MemLp (fun x => fderiv ℝ f x v) 2 volume := by
  let s := tsupport (fderiv ℝ f)
  have hs : IsCompact s := hc.fderiv ℝ
  have hm : Measurable (fun x => fderiv ℝ f x v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp (measurable_fderiv ℝ f)
  have hi : MemLp (s.indicator (fun _ : E => (K : ℝ) * ‖v‖)) 2 volume :=
    memLp_indicator_const 2 hs.measurableSet.nullMeasurableSet _ (Or.inr hs.measure_ne_top)
  apply hi.mono hm.aestronglyMeasurable
  filter_upwards with x
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx, show ‖(K : ℝ) * ‖v‖‖ = (K : ℝ) * ‖v‖ by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]]
    exact ((fderiv ℝ f x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ h) (norm_nonneg v))
  · rw [indicator_of_notMem hx, show fderiv ℝ f x = 0 from image_eq_zero_of_notMem_tsupport hx]
    simp

/-- Integration by parts with complex Schwartz tests and a real Lipschitz function. -/
theorem integral_schwartz_direction (h : LipschitzWith K f) (hc : HasCompactSupport f)
    (v : E) (φ : 𝓢(E, ℂ)) :
    (∫ x, f x • fderiv ℝ φ x v) = -(∫ x, fderiv ℝ f x v • φ x) := by
  have hd := h.memLp_directional_fderiv hc v
  have hf := h.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hc
  have hm : MemLp (fun x => fderiv ℝ φ x v) 2 volume := by
    exact MemLp.ae_eq (Filter.Eventually.of_forall fun x => lineDerivOp_apply_eq_fderiv _ _ x) ((∂_{v} φ).memLp 2 volume)
  have hi : Integrable (fun x => f x • fderiv ℝ φ x v) := memLp_one_iff_integrable.mp (hf.smul hm)
  have hj : Integrable (fun x => fderiv ℝ f x v • φ x) := memLp_one_iff_integrable.mp (hd.smul (φ.memLp 2))
  have hs : LipschitzWith ((SchwartzMap.seminorm ℝ 0 1 φ).toNNReal) φ := by
    apply lipschitzWith_of_nnNorm_fderiv_le φ.differentiable
    intro x
    exact_mod_cast (show ‖fderiv ℝ φ x‖ ≤ (↑((SchwartzMap.seminorm ℝ 0 1 φ).toNNReal) : ℝ) by
      rw [Real.coe_toNNReal _ (apply_nonneg _ _)]
      simpa only [norm_iteratedFDeriv_one] using φ.norm_iteratedFDeriv_le_seminorm ℝ 1 x)
  have he (L : ℂ →L[ℝ] ℝ) : L (∫ x, f x • fderiv ℝ φ x v) =
      L (-(∫ x, fderiv ℝ f x v • φ x)) := by
    rw [map_neg, ← L.integral_comp_comm hi, ← L.integral_comp_comm hj, ← integral_neg]
    have aux := (L.lipschitzWith.comp hs).integral_lineDeriv_mul_eq (μ := (volume : Measure E)) h hc v
    calc _ = ∫ x, lineDeriv ℝ (L ∘ φ) x v * f x := by
               apply integral_congr_ae; filter_upwards with x
               rw [((L.differentiableAt.comp x (φ.differentiable x))).lineDeriv_eq_fderiv,
                 fderiv_comp _ L.differentiableAt (φ.differentiable x), L.fderiv,
                 ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul, mul_comm]
         _ = _ := by
               rw [aux]; apply integral_congr_ae
               filter_upwards [h.ae_differentiableAt (μ := (volume : Measure E))] with x hx
               rw [hx.lineDeriv_eq_fderiv, map_neg, map_smul, smul_eq_mul]
               simp
  exact Complex.ext (he Complex.reCLM) (he Complex.imCLM)

/-- The distributional derivative is represented by the ordinary derivative almost everywhere. -/
theorem toDistribution_lineDeriv (h : LipschitzWith K f) (hc : HasCompactSupport f) (v : E) :
    let hf := (h.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hc).ofReal (K := ℂ)
    let hd := (h.memLp_directional_fderiv hc v).ofReal (K := ℂ)
    ∂_{v} (Lp.toTemperedDistribution (hf.toLp _)) = Lp.toTemperedDistribution (hd.toLp _) := by
  intro hf hd
  ext φ
  rw [lineDerivOp_apply_apply, map_neg, Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
  have eq₁ : (∫ x, (∂_{v} φ) x • (hf.toLp _ x)) = ∫ x, f x • fderiv ℝ φ x v := by
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, lineDerivOp_apply_eq_fderiv, smul_eq_mul, RCLike.real_smul_eq_coe_mul, mul_comm]
  have eq₂ : (∫ x, φ x • (hd.toLp _ x)) = ∫ x, fderiv ℝ f x v • φ x := by
    apply integral_congr_ae
    filter_upwards [hd.coeFn_toLp] with x hx
    rw [hx, smul_eq_mul, RCLike.real_smul_eq_coe_mul, mul_comm]
  rw [eq₁, eq₂, h.integral_schwartz_direction hc, neg_neg]

theorem memSobolev_one_of_hasCompactSupport (h : LipschitzWith K f) (hc : HasCompactSupport f) :
    let hf := (h.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hc).ofReal (K := ℂ)
    MemSobolev 1 2 (Lp.toTemperedDistribution (hf.toLp _)) := by
  intro hf
  apply memSobolev_one_of_lineDeriv (stdOrthonormalBasis ℝ E)
    (memSobolev_zero_iff.mpr ⟨_,rfl⟩)
  intro i
  exact memSobolev_zero_iff.mpr ⟨_, h.toDistribution_lineDeriv hc _⟩

end LipschitzWith
