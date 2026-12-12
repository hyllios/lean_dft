/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.MeasureTheory.Group.Integral

/-!
# A continuous function with a continuous weak derivative is `C¹`

Let `u : E → ℝ` be continuous on a finite-dimensional real inner product space and `D : E → E →L ℝ`
continuous, with `∫ u ∂_w ζ = -∫ ζ D(·) w` for every smooth compactly supported `ζ` and every
direction `w`. Then `u` is differentiable with `Du = D`, hence `C¹`.

The proof mollifies. For a normed bump `ρ`, `ρ ⋆ u` is smooth with derivative `(Dρ) ⋆ u`, and the
weak identity turns this into `ρ ⋆ D`. As the bump shrinks, `ρ ⋆ u → u` pointwise and
`ρ ⋆ D → D` locally uniformly, so the limit is differentiable with derivative `D`.

## Main results

* `ForMathlib.hasFDerivAt_of_weakDeriv`: `HasFDerivAt u (D x) x` for every `x`.
* `ForMathlib.contDiff_one_of_weakDeriv`: `u` is `C¹` with `fderiv ℝ u = D`.
-/

namespace ForMathlib

open MeasureTheory Set Filter Topology Metric
open scoped Convolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The `k`-th mollifier radius bump: `rIn = 1/(2(k+1))`, `rOut = 1/(k+1)`. -/
noncomputable def molBump (k : ℕ) : ContDiffBump (0 : E) where
  rIn := 1 / (2 * (k + 1))
  rOut := 1 / (k + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma molBump_rOut (k : ℕ) : (molBump (E := E) k).rOut = 1 / (k + 1) := rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma tendsto_molBump_rOut : Tendsto (fun k : ℕ => (molBump (E := E) k).rOut) atTop (𝓝 0) := by
  simp only [molBump_rOut]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- Mollification of a continuous function converges pointwise. -/
lemma tendsto_molBump_convolution {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {g : E → F} (hg : Continuous g) (x : E) :
    Tendsto
      (fun k => ((molBump (E := E) k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x)
      atTop (𝓝 (g x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuous_iff.mp hg x (ε / 2) (by positivity)
  filter_upwards [(tendsto_order.1 (tendsto_molBump_rOut (E := E))).2 δ hδ] with k hk
  refine lt_of_le_of_lt (b := ε / 2)
    ((molBump (E := E) k).dist_normed_convolution_le hg.aestronglyMeasurable
    fun y hy => ?_) (by linarith)
  exact (hδg y ((mem_ball.mp hy).trans hk)).le

/-- Mollification of a continuous function converges locally uniformly. -/
lemma tendstoLocallyUniformlyOn_molBump {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {g : E → F} (hg : Continuous g) :
    TendstoLocallyUniformlyOn
      (fun k => (molBump (E := E) k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) g
      atTop
      univ := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x _
  have hK : IsCompact (closedBall x 2) := isCompact_closedBall x 2
  obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hg.continuousOn) (ε / 2) (by positivity)
  refine ⟨closedBall x 1, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x one_pos), ?_⟩
  filter_upwards [(tendsto_order.1 (tendsto_molBump_rOut (E := E))).2 (min δ 1) (lt_min hδ one_pos)]
    with k hk y hy
  rw [dist_comm]
  refine lt_of_le_of_lt (b := ε / 2)
    ((molBump (E := E) k).dist_normed_convolution_le hg.aestronglyMeasurable
    fun z hz => ?_) (by linarith)
  have hz' : dist z y < min δ 1 := (mem_ball.mp hz).trans hk
  have hy2 : y ∈ closedBall x 2 := closedBall_subset_closedBall (by norm_num) hy
  have hz2 : z ∈ closedBall x 2 := by
    rw [mem_closedBall] at hy ⊢
    linarith [dist_triangle z y x, min_le_right δ 1]
  exact (hδg z hz2 y hy2 (hz'.trans_le (min_le_left _ _))).le

variable {u : E → ℝ} {D : E → E →L[ℝ] ℝ}

/-- The derivative of a mollification is the mollification of the weak derivative. -/
lemma fderiv_convolution_eq_of_locallyIntegrable_weakDeriv (hu : LocallyIntegrable u volume) (hD : Continuous D)
    (hweak : ∀ ζ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ζ → HasCompactSupport ζ → ∀ w : E,
      ∫ x, u x * fderiv ℝ ζ x w = -∫ x, ζ x * D x w)
    (φ : ContDiffBump (0 : E)) (x : E) :
    (fderiv ℝ (φ.normed volume) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompL E, volume] u) x =
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] D) x := by
  set ρ := φ.normed volume
  have hρ : ContDiff ℝ (⊤ : ℕ∞) ρ := φ.contDiff_normed
  have hρc : HasCompactSupport ρ := φ.hasCompactSupport_normed
  -- the test function `ζ s = ρ (x - s)`
  set ζ : E → ℝ := fun s => ρ (x - s)
  have hζ : ContDiff ℝ (⊤ : ℕ∞) ζ := hρ.comp (contDiff_const.sub contDiff_id)
  have hζc : HasCompactSupport ζ := by
    simpa [ζ, sub_eq_add_neg, Function.comp_def] using
      (hρc.comp_homeomorph (Homeomorph.subLeft x))
  have hdζ : ∀ s w, fderiv ℝ ζ s w = -fderiv ℝ ρ (x - s) w := fun s w => by
    have h1 : HasFDerivAt (fun s : E => x - s) (-ContinuousLinearMap.id ℝ E) s := by
      simpa using (hasFDerivAt_id s).const_sub x
    have h2 : HasFDerivAt ζ ((fderiv ℝ ρ (x - s)).comp (-ContinuousLinearMap.id ℝ E)) s :=
      (hρ.differentiable (by simp) (x - s)).hasFDerivAt.comp s h1
    rw [h2.fderiv]
    simp
  ext w
  rw [convolution_def, convolution_def, ContinuousLinearMap.integral_apply,
    ContinuousLinearMap.integral_apply]
  · simp only [ContinuousLinearMap.precompL_apply, ContinuousLinearMap.lsmul_apply,
      smul_apply, smul_eq_mul]
    -- substitute `t = x - s`
    have e1 : ∫ t, fderiv ℝ ρ t w * u (x - t) = ∫ s, fderiv ℝ ρ (x - s) w * u s := by
      rw [← integral_sub_left_eq_self (fun t => fderiv ℝ ρ t w * u (x - t)) volume x]
      simp
    have e2 : ∫ t, ρ t * D (x - t) w = ∫ s, ρ (x - s) * D s w := by
      rw [← integral_sub_left_eq_self (fun t => ρ t * D (x - t) w) volume x]
      simp
    rw [e1, e2]
    have := hweak ζ hζ hζc w
    simp only [hdζ, mul_neg, integral_neg, neg_inj] at this
    simpa [ζ, mul_comm] using this
  · exact hρc.convolutionExists_left (μ := volume) _ hρ.continuous hD.locallyIntegrable x
  · exact (hρc.fderiv ℝ).convolutionExists_left (μ := volume) _
      (hρ.continuous_fderiv (by simp)) hu x

/-- The derivative of a mollification is the mollification of the weak derivative. -/
lemma fderiv_convolution_eq_of_weakDeriv (hu : Continuous u) (hD : Continuous D)
    (hweak : ∀ ζ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ζ → HasCompactSupport ζ → ∀ w : E,
      ∫ x, u x * fderiv ℝ ζ x w = -∫ x, ζ x * D x w)
    (φ : ContDiffBump (0 : E)) (x : E) :
    (fderiv ℝ (φ.normed volume) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompL E, volume] u) x =
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] D) x :=
  fderiv_convolution_eq_of_locallyIntegrable_weakDeriv hu.locallyIntegrable hD hweak φ x

/-- A locally integrable function with vanishing distributional gradient is
almost everywhere constant on the full Euclidean space. -/
theorem ae_const_of_zero_weakDeriv (hu : LocallyIntegrable u volume)
    (hw : ∀ ζ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ζ → HasCompactSupport ζ → ∀ w : E,
      ∫ x, u x * fderiv ℝ ζ x w = 0) : ∃ c : ℝ, u =ᵐ[volume] fun _ => c := by
  let v (k : ℕ) := (molBump (E := E) k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
  have deriv (k : ℕ) (x : E) : HasFDerivAt (v k) (0 : E →L[ℝ] ℝ) x := by
    have h := ((molBump (E := E) k).hasCompactSupport_normed
      (μ := volume)).hasFDerivAt_convolution_left (μ := volume) (ContinuousLinearMap.lsmul ℝ ℝ)
      ((molBump (E := E) k).contDiff_normed (μ := volume) (n := 1)) hu x
    have eq := fderiv_convolution_eq_of_locallyIntegrable_weakDeriv (D := fun _ => 0)
      hu continuous_const (fun ζ hz hc w => by simpa using hw ζ hz hc w) (molBump k) x
    rw [eq] at h
    simpa [convolution_def] using h
  have const (k : ℕ) (x y : E) : v k x = v k y := by
    exact is_const_of_fderiv_eq_zero (fun z => (deriv k z).differentiableAt) (fun z => (deriv k z).fderiv) x y
  have ratio : ∀ᶠ k : ℕ in atTop, (molBump (E := E) k).rOut ≤ 2*(molBump (E := E) k).rIn := by
    filter_upwards with k
    change 1 / ((k : ℝ)+1) ≤ 2*(1/(2*((k : ℝ)+1)))
    rw [one_div,one_div,mul_inv_rev]
    linarith
  have ae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable tendsto_molBump_rOut ratio hu
  obtain ⟨y,hy⟩ := ae.exists
  refine ⟨u y,ae.mono fun x hx => tendsto_nhds_unique hx ?_⟩
  exact hy.congr fun k => const k y x

/-- **A continuous function with a continuous weak derivative is differentiable**, with
derivative the weak derivative. -/
theorem hasFDerivAt_of_weakDeriv (hu : Continuous u) (hD : Continuous D)
    (hweak : ∀ ζ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ζ → HasCompactSupport ζ → ∀ w : E,
      ∫ x, u x * fderiv ℝ ζ x w = -∫ x, ζ x * D x w) (x : E) :
    HasFDerivAt u (D x) x := by
  refine hasFDerivAt_of_tendstoLocallyUniformlyOn (l := atTop) isOpen_univ
    (f := fun k => (molBump (E := E) k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u)
    (f' := fun k => (molBump (E := E) k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] D)
    (tendstoLocallyUniformlyOn_molBump hD) (fun k y _ => ?_)
    (fun y _ => tendsto_molBump_convolution hu y) (mem_univ x)
  have h := ((molBump (E := E) k).hasCompactSupport_normed
    (μ := volume)).hasFDerivAt_convolution_left (μ := volume) (ContinuousLinearMap.lsmul ℝ ℝ)
    ((molBump (E := E) k).contDiff_normed (μ := volume) (n := 1)) hu.locallyIntegrable y
  rwa [fderiv_convolution_eq_of_weakDeriv hu hD hweak] at h

/-- **A continuous function with a continuous weak derivative is `C¹`**, and its derivative is the
weak derivative. -/
theorem contDiff_one_of_weakDeriv (hu : Continuous u) (hD : Continuous D)
    (hweak : ∀ ζ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ζ → HasCompactSupport ζ → ∀ w : E,
      ∫ x, u x * fderiv ℝ ζ x w = -∫ x, ζ x * D x w) :
    ContDiff ℝ 1 u ∧ fderiv ℝ u = D := by
  have hf : fderiv ℝ u = D := funext fun x => (hasFDerivAt_of_weakDeriv hu hD hweak x).fderiv
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨fun x => (hasFDerivAt_of_weakDeriv hu hD hweak x)
    |>.differentiableAt, hf ▸ hD⟩, hf⟩

end ForMathlib
