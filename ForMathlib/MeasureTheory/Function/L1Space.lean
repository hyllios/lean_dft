/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Limits of `L¹`-Cauchy sequences of functions

## Main results

* `MeasureTheory.exists_integrable_tendsto_of_integral_abs_sub_le`: if
  `∫ |r_M - r_K| ≤ f M + f K` with `f → 0`, then `r_M → R` in `L¹` for some integrable `R`;
* `MeasureTheory.tendsto_integral_mul_of_integral_abs_sub`: `L¹` convergence `r_M → R` gives
  `∫ g r_M → ∫ g R` for bounded measurable `g`;
* `Real.sqrt_add_le_sqrt_add_sqrt`: `√(x + y) ≤ √x + √y`.
-/

open Filter Topology

/-- `√(x + y) ≤ √x + √y`. -/
theorem Real.sqrt_add_le_sqrt_add_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    √(x + y) ≤ √x + √y := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]

namespace MeasureTheory

/-- **Completeness of `L¹`, quantitatively**: if `∫ |r_M - r_K| ≤ f M + f K` with `f → 0`, the
`r_M` converge in `L¹` to an integrable function. -/
theorem exists_integrable_tendsto_of_integral_abs_sub_le {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {r : ℕ → α → ℝ} (hr : ∀ M, Integrable (r M) μ)
    {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    (hd : ∀ M K, ∫ a, |r M a - r K a| ∂μ ≤ f M + f K) :
    ∃ R : α → ℝ, Integrable R μ ∧ Tendsto (fun M => ∫ a, |r M a - R a| ∂μ) atTop (𝓝 0) := by
  set s : ℕ → α →₁[μ] ℝ := fun M => (hr M).toL1 (r M)
  have hs : CauchySeq s := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hf) (ε / 2) (half_pos hε)
    refine ⟨N, fun M hM K hK => ?_⟩
    have h1 := hN M hM
    have h2 := hN K hK
    rw [Real.dist_eq, sub_zero] at h1 h2
    have e : dist (s M) (s K) = ∫ a, |r M a - r K a| ∂μ := by
      simp only [s]
      rw [dist_eq_norm, ← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm]
      simp only [Pi.sub_apply, Real.norm_eq_abs]
    rw [e]
    linarith [le_abs_self (f M), le_abs_self (f K), hd M K]
  obtain ⟨R, hR⟩ := cauchySeq_tendsto_of_complete hs
  refine ⟨R, L1.integrable_coeFn R, (tendsto_iff_dist_tendsto_zero.1 hR).congr fun M => ?_⟩
  rw [L1.dist_eq_integral_dist]
  refine integral_congr_ae ?_
  filter_upwards [(hr M).coeFn_toL1] with a ha
  rw [ha, Real.dist_eq]

/-- `L¹` convergence `r_M → R` gives `∫ g r_M → ∫ g R` for every bounded measurable `g`. -/
theorem tendsto_integral_mul_of_integral_abs_sub {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ} (hg : AEStronglyMeasurable g μ) {C : ℝ} (hC : ∀ a, |g a| ≤ C)
    {r : ℕ → α → ℝ} {R : α → ℝ} (hr : ∀ M, Integrable (r M) μ) (hR : Integrable R μ)
    (h : Tendsto (fun M => ∫ a, |r M a - R a| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun M => ∫ a, g a * r M a ∂μ) atTop (𝓝 (∫ a, g a * R a ∂μ)) := by
  have hgi : ∀ {F : α → ℝ}, Integrable F μ → Integrable (fun a => g a * F a) μ :=
    fun hF => hF.bdd_mul hg (ae_of_all _ fun a => by rw [Real.norm_eq_abs]; exact hC a)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun M => ?_) (by simpa using h.const_mul C)
  rw [← integral_sub (hgi (hr M)) (hgi hR), ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono ((hgi (hr M)).sub (hgi hR)).norm
    (((hr M).sub hR).abs.const_mul C) fun a => ?_)
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right (hC a) (abs_nonneg _)

end MeasureTheory
