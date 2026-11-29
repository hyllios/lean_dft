/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integration by parts for an integral primitive and a differentiable Hilbert curve

## Main results

* `intervalIntegral_inner_primitive_parts` tests a Bochner primitive of an L¹ velocity
  against a C¹ curve, including the boundary values. (statement pending approval)
-/

namespace ForMathlib

open Set MeasureTheory Complex
open scoped ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem primitive_inner_left {μ : Measure ℝ} {v : ℝ → H} (h : Integrable v μ) (c : H) :
    (∫ r, inner ℂ (v r) c ∂μ) = inner ℂ (∫ r, v r ∂μ) c := by
  calc
    _ = ∫ r, conj (inner ℂ c (v r)) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun r => (inner_conj_symm (v r) c).symm)
    _ = _ := by rw [integral_conj, integral_inner h, inner_conj_symm]

/-- Exchange the time variables on the lower triangle of the square. -/
private theorem primitive_triangle {b : ℝ} {v w : ℝ → H}
    (hv : IntervalIntegrable v volume 0 b) (hw : IntervalIntegrable w volume 0 b) :
    let μ := volume.restrict (Ioc (0 : ℝ) b)
    let left := fun s => inner ℂ (∫ r in (0 : ℝ)..s, v r) (w s)
    let right := fun r => inner ℂ (v r) (∫ s in r..b, w s)
    Integrable left μ ∧ Integrable right μ ∧ (∫ s, left s ∂μ) = ∫ r, right r ∂μ := by
  let μ := volume.restrict (Ioc (0 : ℝ) b)
  let F (r s : ℝ) := if r < s then inner ℂ (v r) (w s) else 0
  have hv' : Integrable v μ := hv.1
  have hw' : Integrable w μ := hw.1
  have hF : Integrable F.uncurry (μ.prod μ) := by
    have h := hv'.op_fst_snd (op := inner ℂ) continuous_inner
      ⟨1, fun x y => by simpa using norm_inner_le_norm (𝕜 := ℂ) x y⟩ hw'
    exact h.indicator (measurableSet_lt measurable_fst measurable_snd)
  have hl : (fun s => ∫ r, F r s ∂μ) =ᵐ[μ]
      fun s => inner ℂ (∫ r in (0 : ℝ)..s, v r) (w s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hset : Iio s ∩ Ioc 0 b = Ioo 0 s := by ext r; simp; grind
    change (∫ r, (Iio s).indicator (fun r => inner ℂ (v r) (w s)) r ∂μ) = _
    dsimp only [μ]
    rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      hset, ← integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le hs.1.le]
    exact primitive_inner_left (hv.1.mono_set (Ioc_subset_Ioc_right hs.2)) _
  have hr : (fun r => ∫ s, F r s ∂μ) =ᵐ[μ]
      fun r => inner ℂ (v r) (∫ s in r..b, w s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hset : Ioi r ∩ Ioc 0 b = Ioc r b := by ext s; simp; grind
    change (∫ s, (Ioi r).indicator (fun s => inner ℂ (v r) (w s)) s ∂μ) = _
    dsimp only [μ]
    rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      hset, intervalIntegral.integral_of_le hr.2]
    exact integral_inner (hw.1.mono_set (Ioc_subset_Ioc_left hr.1.le)) _
  exact ⟨hF.integral_prod_right.congr hl, hF.integral_prod_left.congr hr,
    (integral_congr_ae hl).symm.trans ((integral_integral_swap hF).symm.trans
      (integral_congr_ae hr))⟩

/-- Two Bochner primitives of L¹ velocities obey endpoint integration by parts.
This proof uses the two triangular regions in the square of time variables. -/
theorem intervalIntegral_inner_primitives
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {t : ℝ} (ht : 0 ≤ t) (y v z w : ℝ → X)
    (hv : IntervalIntegrable v volume 0 t) (hw : IntervalIntegrable w volume 0 t)
    (hy : ∀ s ∈ Icc 0 t, y s = y 0 + ∫ r in (0 : ℝ)..s, v r)
    (hz : ∀ s ∈ Icc 0 t, z s = z 0 + ∫ r in (0 : ℝ)..s, w r) :
    inner ℂ (y t) (z t) - inner ℂ (y 0) (z 0) =
      ∫ s in (0 : ℝ)..t, inner ℂ (v s) (z s) + inner ℂ (y s) (w s)
  := by
  let μ := volume.restrict (Ioc (0 : ℝ) t)
  have hftc (r : ℝ) (hr : r ∈ Icc 0 t) : (∫ s in r..t, w s) = z t - z r := by
    have h1 : IntervalIntegrable w volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1).2
        (hw.1.mono_set (Ioc_subset_Ioc_right hr.2))
    have h2 : IntervalIntegrable w volume r t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.2).2
        (hw.1.mono_set (Ioc_subset_Ioc_left hr.1))
    rw [hz t ⟨ht, le_rfl⟩, hz r hr, ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    abel
  let l (s : ℝ) := inner ℂ (∫ r in (0 : ℝ)..s, v r) (w s)
  let r (s : ℝ) := inner ℂ (v s) (∫ u in s..t, w u)
  obtain ⟨hl, hr, hswap⟩ := primitive_triangle hv hw
  let a (s : ℝ) := inner ℂ (v s) (z t)
  let c (s : ℝ) := inner ℂ (y 0) (w s)
  have ha : Integrable a μ := hv.1.inner_const _
  have hc' : Integrable c μ := hw.1.const_inner _
  have heq : (fun s => inner ℂ (v s) (z s) + inner ℂ (y s) (w s)) =ᵐ[μ]
      fun s => (a s + c s) + l s - r s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [show y s = _ from hy s ⟨hs.1.le, hs.2⟩, inner_add_left]
    simp only [a, c, l, r, hftc s ⟨hs.1.le, hs.2⟩, inner_sub_right]
    abel
  have ht0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  change Integrable l μ at hl
  change Integrable r μ at hr
  have hac : Integrable (fun s => a s + c s) μ := ha.add hc'
  have hacl : Integrable (fun s => a s + c s + l s) μ := hac.add hl
  rw [intervalIntegral.integral_of_le ht, integral_congr_ae heq,
    integral_sub hacl hr, integral_add hac hl, integral_add ha hc']
  have hint : (∫ s, l s ∂μ) = ∫ s, r s ∂μ := hswap
  have ha' : (∫ s, a s ∂μ) = inner ℂ (∫ s in (0 : ℝ)..t, v s) (z t) := by
    rw [intervalIntegral.integral_of_le ht]
    exact primitive_inner_left hv.1 _
  have hc'' : (∫ s, c s ∂μ) = inner ℂ (y 0) (z t - z 0) := by
    rw [← hftc 0 ht0, intervalIntegral.integral_of_le ht]
    exact integral_inner hw.1 _
  rw [hint, ha', hc'', hy t ⟨ht, le_rfl⟩, inner_add_left, inner_sub_right]
  abel

/-- Endpoint integration by parts for a Bochner L¹ primitive and a Hilbert-valued curve
with continuous derivative on the closed interval. -/
theorem intervalIntegral_inner_primitive_parts
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {t : ℝ} (ht : 0 ≤ t) (y v z z' : ℝ → X)
    (hv : IntervalIntegrable v volume 0 t)
    (hy : ∀ s ∈ Icc 0 t, y s = y 0 + ∫ r in (0 : ℝ)..s, v r)
    (hc : ContinuousOn z' (Icc 0 t))
    (hd : ∀ s ∈ Icc 0 t, HasDerivWithinAt z (z' s) (Icc 0 t) s) :
    inner ℂ (y t) (z t) - inner ℂ (y 0) (z 0) =
      ∫ s in (0 : ℝ)..t, inner ℂ (v s) (z s) + inner ℂ (y s) (z' s)
  := by
  have hw := hc.intervalIntegrable_of_Icc ht (μ := volume)
  apply intervalIntegral_inner_primitives ht y v z z' hv hw hy
  intro s hs
  have hsub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
  have hf : (∫ r in (0 : ℝ)..s, z' r) = z s - z 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
      (fun r hr => ((hd r (hsub hr)).mono hsub).continuousWithinAt)
    · intro r hr
      exact (hd r (hsub (Ioo_subset_Icc_self hr))).hasDerivAt
        (Icc_mem_nhds hr.1 (hr.2.trans_le hs.2))
    · exact (hc.mono hsub).intervalIntegrable_of_Icc hs.1
  rw [hf]
  abel

end ForMathlib
