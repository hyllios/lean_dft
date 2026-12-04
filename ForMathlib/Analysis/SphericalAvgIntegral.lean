/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Analysis.SphericalAverage
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Spherical averages of parametric integrals

Let `H : E → Y → ℝ` be jointly continuous and dominated near `a` by an integrable `D`, with the
Lipschitz-type bound `|H r y - H a y| ≤ ‖r - a‖ D y`. Suppose almost every `H · y` has a cusp at
`a`, meaning its spherical average about `a` has right derivative `κ H a y` at `0`. Then so does
`r ↦ ∫ H r y dμ(y)`. This is the exchange of limits behind Steiner's density cusp (K6.1 in
the Kato regularity proposal (`git show 8f005a9:docs/proposals/kato-regularity-2026-11.md`)).

## Main results

* `ForMathlib.continuous_integral_of_locally_dominated`.
* `ForMathlib.hasDerivWithinAt_sphericalAvg_integral`.
* `ForMathlib.differentiableAt_integral_of_dominated`: the same hypotheses with almost everywhere
  differentiability at `a` give differentiability of the integral at `a`.
-/

namespace ForMathlib

open MeasureTheory Metric Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
  {μ : Measure Y} {H : E → Y → ℝ}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology Y] in
lemma integrable_of_dominated (hH : Continuous (Function.uncurry H)) {D : Y → ℝ}
    (hD : Integrable D μ) {r : E} (hb : ∀ y, |H r y| ≤ D y) : Integrable (H r) μ :=
  hD.mono' (hH.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hb y)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology Y] in
/-- A jointly continuous, locally dominated parametric integral is continuous. -/
theorem continuous_integral_of_locally_dominated (hH : Continuous (Function.uncurry H))
    (hdom : ∀ a, ∃ D : Y → ℝ, Integrable D μ ∧ ∀ y, ∀ r ∈ closedBall a 1, |H r y| ≤ D y) :
    Continuous fun r => ∫ y, H r y ∂μ := by
  refine continuous_iff_continuousAt.mpr fun a => ?_
  obtain ⟨D, hD, hb⟩ := hdom a
  refine continuousAt_of_dominated (bound := D)
    (Eventually.of_forall fun r =>
      (hH.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable) ?_ hD
    (ae_of_all _ fun y => (hH.comp (continuous_id.prodMk continuous_const)).continuousAt)
  filter_upwards [closedBall_mem_nhds a one_pos] with r hr
  exact ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hb y r hr

omit [SecondCountableTopology Y] in
/-- **Differentiation under the integral.** If `H` is jointly continuous, dominated at `a` with a
Lipschitz-type bound near `a`, and `H · y` is differentiable at `a` for almost every `y`, then
`r ↦ ∫ H r y dμ` is differentiable at `a`. -/
theorem differentiableAt_integral_of_dominated [SFinite μ] (hH : Continuous (Function.uncurry H))
    {a : E} {D : Y → ℝ} (hD : Integrable D μ) (hbd : ∀ y, |H a y| ≤ D y)
    (hlip : ∀ y, ∀ r ∈ closedBall a 1, |H r y - H a y| ≤ ‖r - a‖ * D y)
    (hdiff : ∀ᵐ y ∂μ, DifferentiableAt ℝ (fun r => H r y) a) :
    DifferentiableAt ℝ (fun r => ∫ y, H r y ∂μ) a := by
  have hswap : Continuous (Function.uncurry fun (y : Y) (r : E) => H r y) :=
    hH.comp continuous_swap
  have hF'm : AEStronglyMeasurable (fun y => fderiv ℝ (fun r => H r y) a) μ :=
    ((measurable_fderiv_with_param ℝ hswap).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have h := hasFDerivAt_integral_of_dominated_loc_of_lip' (μ := μ) (F := H) (x₀ := a)
    (F' := fun y => fderiv ℝ (fun r => H r y) a) (bound := D) (closedBall_mem_nhds a one_pos)
    (fun r _ => (hH.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (integrable_of_dominated hH hD hbd) hF'm
    (ae_of_all _ fun y r hr => by rw [Real.norm_eq_abs, mul_comm]; exact hlip y r hr) hD
    (hdiff.mono fun y hy => hy.hasFDerivAt)
  exact h.2.differentiableAt

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma Ici_sdiff_self' : Ici (0 : ℝ) \ {0} = Ioi 0 := by
  ext s; simp [lt_iff_le_and_ne, eq_comm]

variable [Nontrivial E]

omit [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] in
lemma abs_sphericalAvg_sub_le {a : E} {D : Y → ℝ}
    (hH : Continuous (Function.uncurry H))
    (hlip : ∀ y, ∀ r ∈ closedBall a 1, |H r y - H a y| ≤ ‖r - a‖ * D y)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (y : Y) :
    |sphericalAvg (fun r => H r y) a s - H a y| ≤ s * D y := by
  have hc : Continuous fun ω : sphere (0 : E) 1 => H (a + s • (ω : E)) y :=
    hH.comp ((continuous_const.add (continuous_const.smul continuous_subtype_val)).prodMk
      continuous_const)
  have hsub : sphericalAvg (fun r => H r y) a s - H a y =
      ∫ ω, (H (a + s • (ω : E)) y - H a y) ∂sphereMeasure E := by
    rw [integral_sub (integrable_of_continuous_sphere hc) (integrable_const _), integral_const,
      probReal_univ, one_smul]
    rfl
  rw [hsub, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := s * D y) (ae_of_all _ fun ω => ?_)).trans
    (by rw [probReal_univ, mul_one])
  have hω : ‖(ω : E)‖ = 1 := by simp
  have hr : a + s • (ω : E) ∈ closedBall a 1 := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hω, mul_one,
      Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact hs.2
  have := hlip y _ hr
  rwa [add_sub_cancel_left, norm_smul, hω, mul_one, Real.norm_eq_abs, abs_of_nonneg hs.1,
    ← Real.norm_eq_abs] at this

omit [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
lemma sphericalAvg_finset_sum {ι : Type*} (s : Finset ι) {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) (a : E) (t : ℝ) :
    sphericalAvg (fun r => ∑ i ∈ s, f i r) a t = ∑ i ∈ s, sphericalAvg (f i) a t := by
  unfold sphericalAvg
  exact integral_finsetSum s fun i hi => integrable_of_continuous_sphere
    ((hf i hi).comp (continuous_const.add (continuous_const.smul continuous_subtype_val)))

variable [SFinite μ]

/-- **Cusps survive integration.** If `H · y` has a cusp of slope `κ H a y` at `a` for almost
every `y`, and `H` is dominated near `a` with a Lipschitz-type bound, then `∫ H · y dμ` has the
cusp of slope `κ ∫ H a y dμ` at `a`. -/
theorem hasDerivWithinAt_sphericalAvg_integral {a : E} {D : Y → ℝ} {κ : ℝ}
    (hH : Continuous (Function.uncurry H)) (hD : Integrable D μ)
    (hbd : ∀ y, ∀ r ∈ closedBall a 1, |H r y| ≤ D y)
    (hlip : ∀ y, ∀ r ∈ closedBall a 1, |H r y - H a y| ≤ ‖r - a‖ * D y)
    (hcusp : ∀ᵐ y ∂μ, HasDerivWithinAt (sphericalAvg (fun r => H r y) a) (κ * H a y)
      (Ici 0) 0) :
    HasDerivWithinAt (sphericalAvg (fun r => ∫ y, H r y ∂μ) a) (κ * ∫ y, H a y ∂μ)
      (Ici 0) 0 := by
  set g : ℝ → Y → ℝ := fun s y => sphericalAvg (fun r => H r y) a s with hg_def
  -- joint continuity of `(ω, y) ↦ H (a + s ω) y`
  have hjoint : ∀ s : ℝ, Continuous fun p : sphere (0 : E) 1 × Y => H (a + s • (p.1 : E)) p.2 :=
    fun s => hH.comp ((continuous_const.add (continuous_const.smul
      (continuous_subtype_val.comp continuous_fst))).prodMk continuous_snd)
  have hball : ∀ s ∈ Icc (0 : ℝ) 1, ∀ ω : sphere (0 : E) 1, a + s • (ω : E) ∈ closedBall a 1 := by
    intro s hs ω
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
    simp only [norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact hs.2
  -- measurability of `g s`
  have hgm : ∀ s, AEStronglyMeasurable (g s) μ := fun s => by
    have h : StronglyMeasurable (Function.uncurry fun (y : Y) (ω : sphere (0 : E) 1) =>
        H (a + s • (ω : E)) y) :=
      (hH.comp ((continuous_const.add (continuous_const.smul
        (continuous_subtype_val.comp continuous_snd))).prodMk continuous_fst)).stronglyMeasurable
    exact (h.integral_prod_right (ν := sphereMeasure E)).aestronglyMeasurable
  -- Fubini
  have hswap : ∀ s ∈ Icc (0 : ℝ) 1,
      sphericalAvg (fun r => ∫ y, H r y ∂μ) a s = ∫ y, g s y ∂μ := by
    intro s hs
    simp only [hg_def, sphericalAvg]
    refine integral_integral_swap ?_
    refine Integrable.mono' ((integrable_const (1 : ℝ)).mul_prod hD)
      (hjoint s).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    simp only [one_mul, Real.norm_eq_abs]
    exact hbd p.2 _ (hball s hs p.1)
  have hgH : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, |g s y - H a y| ≤ s * D y :=
    fun s hs y => abs_sphericalAvg_sub_le hH hlip hs y
  have hgD : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, |g s y| ≤ D y := fun s hs y => by
    have hc : Continuous fun ω : sphere (0 : E) 1 => H (a + s • (ω : E)) y :=
      (hjoint s).comp (continuous_id.prodMk continuous_const)
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := D y) (ae_of_all _ fun ω => ?_)).trans
      (by rw [probReal_univ, mul_one])
    rw [Real.norm_eq_abs]
    exact hbd y _ (hball s hs ω)
  have hint0 : Integrable (H a) μ :=
    integrable_of_dominated hH hD fun y => hbd y a (mem_closedBall_self zero_le_one)
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_self']
  -- the slope is an integral of slopes
  have hslope : ∀ s ∈ Ioo (0 : ℝ) 1, slope (sphericalAvg (fun r => ∫ y, H r y ∂μ) a) 0 s =
      ∫ y, s⁻¹ * (g s y - H a y) ∂μ := by
    intro s hs
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
    have hgi : Integrable (g s) μ :=
      hD.mono' (hgm s) (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hgD s hsI y)
    rw [slope_def_field, hswap s hsI, sphericalAvg_zero, sub_zero, integral_const_mul,
      integral_sub hgi hint0, div_eq_inv_mul]
  refine Tendsto.congr' (EventuallyEq.symm ?_) (?_ : Tendsto (fun s => ∫ y,
    s⁻¹ * (g s y - H a y) ∂μ) (𝓝[>] 0) (𝓝 (κ * ∫ y, H a y ∂μ)))
  · filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with s hs
    exact hslope s hs
  rw [← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence D ?_ ?_ hD ?_
  · exact Eventually.of_forall fun s =>
      (((hgm s).sub hint0.aestronglyMeasurable).const_mul _)
  · filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with s hs
    refine ae_of_all _ fun y => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hs.1, inv_mul_le_iff₀ hs.1]
    exact hgH s ⟨hs.1.le, hs.2.le⟩ y
  · filter_upwards [hcusp] with y hy
    rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_self'] at hy
    refine hy.congr' (Eventually.of_forall fun s => ?_)
    rw [slope_def_field, sphericalAvg_zero, sub_zero, div_eq_inv_mul]

end ForMathlib
