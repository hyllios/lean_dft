/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The gradient inequality along a real analytic arc

## Main results

* `AnalyticAt.exists_abs_rpow_le_abs_deriv` gives the local one-variable Łojasiewicz
  gradient inequality by comparing the orders of a function and its derivative.
* `exists_gradient_inequality_of_curve_selection` transfers this estimate to higher
  dimensions using an analytic arc through points minimizing the gradient on each level.
-/

open Filter Topology

/-- Near any point of a real analytic function of one variable, a power of its change
in value is bounded by the absolute value of its derivative. -/
theorem AnalyticAt.exists_abs_rpow_le_abs_deriv {f : ℝ → ℝ} {a : ℝ} (hf : AnalyticAt ℝ f a) :
    ∃ c > (0 : ℝ), ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ t in 𝓝 a,
      |f t - f a| ^ (1 - θ) ≤ c * |deriv f t| := by
  let g := fun t => f t - f a
  have hg : AnalyticAt ℝ g a := hf.sub analyticAt_const
  by_cases ht : analyticOrderAt g a = ⊤
  · refine ⟨1, zero_lt_one, 1 / 2, by constructor <;> norm_num, ?_⟩
    filter_upwards [analyticOrderAt_eq_top.mp ht] with t hz
    change f t - f a = 0 at hz
    rw [hz, abs_zero, Real.zero_rpow (by norm_num : (1 : ℝ) - 1 / 2 ≠ 0), one_mul]
    exact abs_nonneg _
  have hn := Nat.cast_analyticOrderNatAt ht
  obtain ⟨m, hm⟩ : ∃ m, analyticOrderNatAt g a = m + 1 := by
    cases h : analyticOrderNatAt g a with
    | zero =>
      rw [h, Nat.cast_zero] at hn
      exact False.elim ((hg.analyticOrderAt_ne_zero.mpr (sub_self _)) hn.symm)
    | succ m => exact ⟨m, rfl⟩
  have hD := analyticOrderAt_deriv_of_pos hg (n := m) (by rw [← hn, hm]; simp)
  have hnD : analyticOrderNatAt (deriv g) a = m := by simp [analyticOrderNatAt, hD]
  obtain ⟨A, hA, hfA⟩ := (hg.isTheta_pow_sub ht).isBigO.exists_pos
  obtain ⟨B, hB, hdB⟩ := (hg.deriv.isTheta_pow_sub (by simp [hD])).symm.isBigO.exists_pos
  let θ := 1 / (m + 2 : ℝ)
  have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 := by
    dsimp [θ]; constructor
    · positivity
    · apply (div_lt_one (by positivity)).2; linarith [Nat.cast_nonneg (α := ℝ) m]
  have he := sub_pos.mpr hθ.2
  have exp_bound : (m : ℝ) ≤ (m + 1) * (1 - θ) := by
    dsimp [θ]; field_simp; nlinarith
  refine ⟨A ^ (1 - θ) * B, mul_pos (Real.rpow_pos_of_pos hA _) hB, θ, hθ, ?_⟩
  have small : ∀ᶠ t in 𝓝 a, |t - a| ≤ 1 := by
    filter_upwards [Metric.ball_mem_nhds a (by norm_num : (0 : ℝ) < 1)] with t ht
    exact (show |t - a| < 1 from ht).le
  filter_upwards [hfA.bound, hdB.bound, small] with t h₁ h₂ hs
  simp only [Real.norm_eq_abs, abs_pow, hm, hnD, g, deriv_sub_const] at h₁ h₂
  calc
    _ ≤ (A * |t - a| ^ (m + 1)) ^ (1 - θ) := Real.rpow_le_rpow (abs_nonneg _) h₁ he.le
    _ = A ^ (1 - θ) * |t - a| ^ (((m : ℝ) + 1) * (1 - θ)) := by
      rw [Real.mul_rpow hA.le (by positivity), Real.rpow_mul (abs_nonneg _)]
      norm_cast
    _ ≤ A ^ (1 - θ) * |t - a| ^ m := by
      rw [← Real.rpow_natCast |t - a| m]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hs (by positivity) exp_bound)
        (by positivity)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h₂ (by positivity)

/-- Transfer the one-variable inequality from an analytic arc that minimizes gradient norm
on its absolute energy levels. The arc may start at another point of the same level. -/
theorem exists_gradient_inequality_of_minimizing_arc {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {x : E} (hx : ContinuousAt f x) {U : Set E} (hU : U ∈ 𝓝 x)
    {arc : ℝ → E} (ha : AnalyticAt ℝ arc 0) (hf : AnalyticAt ℝ f (arc 0))
    (hbase : f (arc 0) = f x)
    (hmin : ∀ᶠ t in 𝓝[>] (0 : ℝ), f (arc t) ≠ f x ∧
      ∀ y ∈ U, |f y - f x| = |f (arc t) - f x| → ‖fderiv ℝ f (arc t)‖ ≤ ‖fderiv ℝ f y‖) :
    ∃ c > (0 : ℝ), ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ y in 𝓝 x,
      |f y - f x| ^ (1 - θ) ≤ c * ‖fderiv ℝ f y‖ := by
  let v := fun t => |f (arc t) - f x|
  have hc : AnalyticAt ℝ (f ∘ arc) 0 := hf.comp ha
  have v0 : v 0 = 0 := by simp [v, hbase]
  obtain ⟨c, hcpos, θ, ht, h1⟩ := hc.exists_abs_rpow_le_abs_deriv
  let K := ‖deriv arc 0‖ + 1
  have hk : 0 < K := by dsimp [K]; positivity
  have speed : ∀ᶠ t in 𝓝 (0 : ℝ), ‖deriv arc t‖ < K :=
    ha.deriv.continuousAt.norm.tendsto.eventually_lt_const (by dsimp [K]; linarith)
  have bound : ∀ᶠ t in 𝓝 (0 : ℝ), v t ^ (1 - θ) ≤ (c * K) * ‖fderiv ℝ f (arc t)‖ := by
    filter_upwards [h1, speed, ha.eventually_analyticAt,
      ha.continuousAt.tendsto.eventually hf.eventually_analyticAt] with t h₁ hs hₐ hf_t
    have chain := hf_t.differentiableAt.hasFDerivAt.comp_hasDerivAt t hₐ.differentiableAt.hasDerivAt
    rw [chain.deriv] at h₁
    simp only [Function.comp_apply, hbase] at h₁
    exact h₁.trans <| calc
      _ ≤ c * (‖fderiv ℝ f (arc t)‖ * ‖deriv arc t‖) :=
        mul_le_mul_of_nonneg_left ((fderiv ℝ f (arc t)).le_opNorm _) hcpos.le
      _ ≤ c * (‖fderiv ℝ f (arc t)‖ * K) := by gcongr
      _ = _ := by ring
  have cont : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt v t :=
    hc.eventually_continuousAt.mono fun t h => (h.sub continuousAt_const).abs
  have good := hmin.and ((bound.and cont).filter_mono nhdsWithin_le_nhds)
  obtain ⟨b, hb, ball⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp good
  let d := b / 2
  have hd : 0 < d := half_pos hb
  have hdb : d < b := half_lt_self hb
  have hlevel : 0 < v d := abs_pos.mpr (sub_ne_zero.mpr (ball ⟨hd, hdb⟩).1.1)
  have span : ContinuousOn v (Set.Icc 0 d) := by
    intro t ht
    rcases ht.1.eq_or_lt with he | hp
    · subst t; exact ((hc.continuousAt.sub continuousAt_const).abs).continuousWithinAt
    · exact (ball ⟨hp, ht.2.trans_lt hdb⟩).2.2.continuousWithinAt
  have near : ∀ᶠ y in 𝓝 x, |f y - f x| < v d :=
    (hx.sub continuousAt_const).abs.tendsto.eventually_lt_const (by simpa using hlevel)
  refine ⟨c * K, mul_pos hcpos hk, θ, ht, ?_⟩
  filter_upwards [near, hU] with y hy hyU
  by_cases hz : f y = f x
  · rw [hz, sub_self, abs_zero, Real.zero_rpow (sub_pos.mpr ht.2).ne']; positivity
  obtain ⟨t, htd, heq⟩ := intermediate_value_Icc hd.le span
    (show |f y - f x| ∈ Set.Icc (v 0) (v d) from ⟨by rw [v0]; exact abs_nonneg _, hy.le⟩)
  have hp : 0 < t := htd.1.lt_of_ne (by
    rintro rfl
    rw [v0] at heq
    exact (abs_pos.mpr (sub_ne_zero.mpr hz)).ne heq)
  have hs := ball ⟨hp, htd.2.trans_lt hdb⟩
  rw [← heq]
  exact hs.2.1.trans (mul_le_mul_of_nonneg_left (hs.1.2 y hyU heq.symm) (by positivity))

/-- Nonzero absolute value levels, restricted to points of smallest gradient norm
in a compact neighborhood. -/
def gradientLevelMinimizers {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x : E) (K : Set E) : Set E :=
  {z | z ∈ K ∧ f z ≠ f x ∧ ∀ y ∈ K, |f y - f x| = |f z - f x| →
    ‖fderiv ℝ f z‖ ≤ ‖fderiv ℝ f y‖}

/-- Analytic curve selection on the minimum-gradient locus suffices for the multivariable
gradient inequality. Compactness supplies a point where to select the arc. -/
theorem exists_gradient_inequality_of_curve_selection {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} (hf : ∀ p, AnalyticAt ℝ f p) (x : E) (K : Set E)
    (compact : IsCompact K) (near : K ∈ 𝓝 x)
    (select : ∀ z ∈ closure (gradientLevelMinimizers f x K), f z = f x →
      ∃ arc : ℝ → E, AnalyticAt ℝ arc 0 ∧ arc 0 = z ∧
        ∀ᶠ t in 𝓝[>] (0 : ℝ), arc t ∈ gradientLevelMinimizers f x K) :
    ∃ c > (0 : ℝ), ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ y in 𝓝 x,
      |f y - f x| ^ (1 - θ) ≤ c * ‖fderiv ℝ f y‖ := by
  by_cases flat : ∀ᶠ y in 𝓝 x, f y = f x
  · refine ⟨1, zero_lt_one, 1 / 2, by constructor <;> norm_num, ?_⟩
    filter_upwards [flat] with y hy
    rw [hy, sub_self, abs_zero, Real.zero_rpow (by norm_num : (1 : ℝ) - 1 / 2 ≠ 0)]
    positivity
  let v := fun y => |f y - f x|
  let S := gradientLevelMinimizers f x K
  have continuous_f : Continuous f := continuous_iff_continuousAt.mpr fun p => (hf p).continuousAt
  have cv : Continuous v := (continuous_f.sub continuous_const).abs
  have cg : Continuous (fun y => ‖fderiv ℝ f y‖) :=
    continuous_iff_continuousAt.mpr fun p => (hf p).fderiv.continuousAt.norm
  have attains (w : E) (hw : w ∈ K) (hne : f w ≠ f x) : v w ∈ v '' S := by
    let level := v ⁻¹' ({v w} : Set ℝ)
    have closed : IsClosed level := isClosed_singleton.preimage cv
    obtain ⟨z, hz, hm⟩ := (compact.inter_right closed).exists_isMinOn
      (show (K ∩ level).Nonempty from ⟨w, hw, rfl⟩) cg.continuousOn
    have eq : v z = v w := hz.2
    refine ⟨z, ⟨hz.1, ?_, ?_⟩, eq⟩
    · intro bad
      have zero : v z = 0 := by simp [v, bad]
      exact (abs_pos.mpr (sub_ne_zero.mpr hne)).ne' (eq.symm.trans zero)
    · intro y hy he
      exact isMinOn_iff.mp hm y ⟨hy, he.trans eq⟩
  have sub : closure S ⊆ K := closure_minimal (fun _ hz => hz.1) compact.isClosed
  have hc := (compact.of_isClosed_subset isClosed_closure sub).image cv
  have zero : v x ∈ v '' closure S := by
    refine hc.isClosed.mem_of_frequently_of_tendsto ?_ cv.continuousAt.tendsto
    have freq : ∃ᶠ y in 𝓝 x, f y ≠ f x := by simpa only [Filter.Frequently, not_not] using flat
    exact (freq.and_eventually near).mono fun y ⟨hne, hy⟩ =>
      Set.image_mono subset_closure (attains y hy hne)
  obtain ⟨z, hz, eq⟩ := zero
  have base : f z = f x := by simpa [v, sub_eq_zero] using eq
  obtain ⟨arc, ha, ha0, hm⟩ := select z hz base
  exact exists_gradient_inequality_of_minimizing_arc (hf x).continuousAt near ha
    (hf _) (ha0 ▸ base) (hm.mono fun _ h => ⟨h.2.1, h.2.2⟩)
