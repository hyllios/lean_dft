/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Spherical averages

The normalised surface measure on the unit sphere of a finite-dimensional real inner product space
and the spherical average `f̄_{x₀}(r) = ⨍_{S} f(x₀ + r ω) dσ(ω)`.

## Main results

* `ForMathlib.sphereMeasure`: `volume.toSphere` normalised to a probability measure.
* `ForMathlib.measurePreserving_sphereEquiv`, `ForMathlib.integral_sphereMap`: the measure is
  invariant under linear isometries.
* `ForMathlib.integral_sphereMeasure_coe`: `∫ ω dσ = 0`.
* `ForMathlib.sphericalAvg`, `ForMathlib.sphericalAvg_zero`: the spherical average and its value
  at `r = 0` (blueprint `def:spherical-avg`).
* `ForMathlib.hasDerivWithinAt_sphericalAvg_zero`: the average of a function that is
  differentiable at `x₀` and continuous on a punctured neighbourhood has right derivative `0` at
  `r = 0` (blueprint `lem:avg-flat`).
-/

namespace ForMathlib

open MeasureTheory Metric Set Filter Topology Asymptotics Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-! ### Linear isometries act on the unit sphere -/

/-- A linear isometry maps the unit sphere to itself. -/
def sphereMap (T : E ≃ₗᵢ[ℝ] E) (ω : sphere (0 : E) 1) : sphere (0 : E) 1 :=
  ⟨T ω, by simp⟩

@[simp] lemma coe_sphereMap (T : E ≃ₗᵢ[ℝ] E) (ω : sphere (0 : E) 1) :
    (sphereMap T ω : E) = T ω := rfl

lemma continuous_sphereMap (T : E ≃ₗᵢ[ℝ] E) : Continuous (sphereMap T) :=
  (T.continuous.comp continuous_subtype_val).subtype_mk _

/-- `sphereMap T` as a homeomorphism of the sphere. -/
def sphereHomeomorph (T : E ≃ₗᵢ[ℝ] E) : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1 where
  toFun := sphereMap T
  invFun := sphereMap T.symm
  left_inv ω := Subtype.ext (by simp)
  right_inv ω := Subtype.ext (by simp)
  continuous_toFun := continuous_sphereMap T
  continuous_invFun := continuous_sphereMap T.symm

/-- The image of `sphereMap T ⁻¹' s` in `E` is `T.symm '' s`. -/
lemma image_val_preimage_sphereMap (T : E ≃ₗᵢ[ℝ] E) (s : Set (sphere (0 : E) 1)) :
    (Subtype.val '' (sphereMap T ⁻¹' s) : Set E) = T.symm '' (Subtype.val '' s) := by
  ext x
  constructor
  · rintro ⟨ω, hω, rfl⟩
    exact ⟨T ω, ⟨sphereMap T ω, hω, rfl⟩, by simp⟩
  · rintro ⟨y, ⟨ω, hω, rfl⟩, rfl⟩
    refine ⟨⟨T.symm ω, by simp⟩, ?_, rfl⟩
    simpa [sphereMap] using hω

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ### The normalised surface measure -/

variable (E) in
/-- The normalised surface measure on the unit sphere: `volume.toSphere` divided by its mass. -/
noncomputable def sphereMeasure : Measure (sphere (0 : E) 1) :=
  ((volume : Measure E).toSphere univ)⁻¹ • (volume : Measure E).toSphere

instance [Nontrivial E] : IsProbabilityMeasure (sphereMeasure E) := by
  constructor
  rw [sphereMeasure, smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _))
    (measure_ne_top _ _)

/-- `volume.toSphere` is invariant under linear isometries. -/
lemma toSphere_map_sphereMap (T : E ≃ₗᵢ[ℝ] E) :
    (volume : Measure E).toSphere.map (sphereMap T) = (volume : Measure E).toSphere := by
  ext s hs
  have hm : Measurable (sphereMap T) := (continuous_sphereMap T).measurable
  rw [Measure.map_apply hm hs, Measure.toSphere_apply' _ (hm hs), Measure.toSphere_apply' _ hs,
    image_val_preimage_sphereMap]
  congr 1
  have : Ioo (0 : ℝ) 1 • (T.symm '' (Subtype.val '' s)) =
      T.symm '' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    rw [← image2_smul, ← image2_smul, image_image2_right_comm]
    intro a b; exact (T.symm.map_smul a b).symm
  have himg : ∀ B : Set E, ⇑T.symm '' B = ⇑T ⁻¹' B := fun B => by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; simpa using hy
    · intro hx; exact ⟨T x, hx, by simp⟩
  rw [this, himg]
  set e : E ≃ᵐ E := T.toHomeomorph.toMeasurableEquiv
  have he : (volume : Measure E).map e = volume := T.measurePreserving.map_eq
  calc volume (⇑T ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)))
      = volume (e ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s))) := rfl
    _ = (volume : Measure E).map e (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) :=
        (e.map_apply _).symm
    _ = _ := by rw [he]

/-- The normalised surface measure is invariant under linear isometries. -/
lemma measurePreserving_sphereEquiv (T : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (sphereHomeomorph T).toMeasurableEquiv (sphereMeasure E)
      (sphereMeasure E) := by
  refine ⟨(sphereHomeomorph T).toMeasurableEquiv.measurable, ?_⟩
  change (sphereMeasure E).map (sphereMap T) = _
  rw [sphereMeasure, Measure.map_smul, toSphere_map_sphereMap]
  exact (continuous_sphereMap T).measurable.aemeasurable

omit [CompleteSpace F] in
/-- Integrals against the normalised surface measure are invariant under linear isometries. -/
lemma integral_sphereMap (T : E ≃ₗᵢ[ℝ] E) (g : sphere (0 : E) 1 → F) :
    ∫ ω, g (sphereMap T ω) ∂sphereMeasure E = ∫ ω, g ω ∂sphereMeasure E :=
  (measurePreserving_sphereEquiv T).integral_comp' g

/-- The centre of mass of the unit sphere is the origin: `∫ ω dσ = 0`. -/
lemma integral_sphereMeasure_coe : ∫ ω, (ω : E) ∂sphereMeasure E = 0 := by
  have h := integral_sphereMap (F := E) (LinearIsometryEquiv.neg ℝ)
    (fun ω : sphere (0 : E) 1 => (ω : E))
  simp only [coe_sphereMap, LinearIsometryEquiv.coe_neg, integral_neg] at h
  have h2 : (2 : ℝ) • ∫ ω, (ω : E) ∂sphereMeasure E = 0 := by
    rw [two_smul]; nth_rw 1 [← h]; exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

omit [NormedSpace ℝ F] [CompleteSpace F] in
lemma integrable_of_continuous_sphere [Nontrivial E] {g : sphere (0 : E) 1 → F}
    (hg : Continuous g) : Integrable g (sphereMeasure E) := by
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  exact hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

/-! ### Spherical averages -/

/-- **Spherical average** (blueprint `def:spherical-avg`):
`f̄_{x₀}(r) = ∫ f(x₀ + r ω) dσ(ω)` with `σ` the normalised surface measure. -/
noncomputable def sphericalAvg (f : E → F) (x₀ : E) (r : ℝ) : F :=
  ∫ ω, f (x₀ + r • (ω : E)) ∂sphereMeasure E

@[simp] lemma sphericalAvg_zero [Nontrivial E] (f : E → F) (x₀ : E) :
    sphericalAvg f x₀ 0 = f x₀ := by
  simp only [sphericalAvg, zero_smul, add_zero]
  rw [integral_const]; simp

/-- **Averages of differentiable functions are flat** (blueprint `lem:avg-flat`). If `f` is
differentiable at `x₀` and continuous on a punctured neighbourhood of `x₀`, then
`r ↦ f̄_{x₀}(r)` has right derivative `0` at `r = 0`. -/
theorem hasDerivWithinAt_sphericalAvg_zero [Nontrivial E] {f : E → F} {x₀ : E}
    (hf : DifferentiableAt ℝ f x₀) (hc : ∀ᶠ x in 𝓝[≠] x₀, ContinuousAt f x) :
    HasDerivWithinAt (sphericalAvg f x₀) 0 (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_isLittleO]
  simp only [sphericalAvg_zero, sub_zero, smul_zero]
  rw [isLittleO_iff]
  intro c hc0
  obtain ⟨δ₁, hδ₁, hδ₁c⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hc)
  obtain ⟨δ₂, hδ₂, hδ₂b⟩ := Metric.eventually_nhds_iff.mp (hf.hasFDerivAt.isLittleO.def hc0)
  filter_upwards [Ico_mem_nhdsGE (lt_min hδ₁ hδ₂)] with r hr
  rcases hr.1.eq_or_lt with h0 | hpos
  · subst h0; simp
  set D := fderiv ℝ f x₀
  have hnorm : ∀ ω : sphere (0 : E) 1, ‖r • (ω : E)‖ = r := fun ω => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, norm_eq_of_mem_sphere, mul_one]
  have hdist : ∀ ω : sphere (0 : E) 1, dist (x₀ + r • (ω : E)) x₀ = r := fun ω => by
    rw [dist_eq_norm, add_sub_cancel_left, hnorm]
  have hcont : Continuous fun ω : sphere (0 : E) 1 => f (x₀ + r • (ω : E)) := by
    refine continuous_iff_continuousAt.mpr fun ω => ?_
    have hx : ContinuousAt f (x₀ + r • (ω : E)) := by
      refine hδ₁c ((hdist ω).trans_lt (hr.2.trans_le (min_le_left _ _))) ?_
      intro h
      have : ‖r • (ω : E)‖ = 0 := by
        rw [show r • (ω : E) = 0 by simpa using congrArg (· - x₀) h, norm_zero]
      rw [hnorm] at this; exact hpos.ne' this
    exact ContinuousAt.comp (g := f) hx
      (by fun_prop : ContinuousAt (fun ω : sphere (0 : E) 1 => x₀ + r • (ω : E)) ω)
  have hint1 := integrable_of_continuous_sphere hcont
  have hintω : Integrable (fun ω : sphere (0 : E) 1 => r • (ω : E)) (sphereMeasure E) :=
    integrable_of_continuous_sphere (by fun_prop)
  have hintD : Integrable (fun ω : sphere (0 : E) 1 => D (r • (ω : E))) (sphereMeasure E) :=
    integrable_of_continuous_sphere (by fun_prop)
  have key : sphericalAvg f x₀ r - f x₀ =
      ∫ ω, (f (x₀ + r • (ω : E)) - f x₀ - D (r • (ω : E))) ∂sphereMeasure E := by
    have h1 : ∫ ω, (f (x₀ + r • (ω : E)) - f x₀ - D (r • (ω : E))) ∂sphereMeasure E =
        (∫ ω, (f (x₀ + r • (ω : E)) - f x₀) ∂sphereMeasure E) -
          ∫ ω, D (r • (ω : E)) ∂sphereMeasure E :=
      integral_sub (hint1.sub (integrable_const (f x₀))) hintD
    have h2 : ∫ ω, (f (x₀ + r • (ω : E)) - f x₀) ∂sphereMeasure E =
        (∫ ω, f (x₀ + r • (ω : E)) ∂sphereMeasure E) - ∫ _ω, f x₀ ∂sphereMeasure E :=
      integral_sub hint1 (integrable_const (f x₀))
    rw [h1, h2, ContinuousLinearMap.integral_comp_comm D hintω, integral_smul,
      integral_sphereMeasure_coe, integral_const]
    simp [sphericalAvg]
  rw [key, Real.norm_eq_abs, abs_of_pos hpos]
  have hb : ∀ ω : sphere (0 : E) 1, ‖f (x₀ + r • (ω : E)) - f x₀ - D (r • (ω : E))‖ ≤ c * r := by
    intro ω
    have := hδ₂b ((hdist ω).trans_lt (hr.2.trans_le (min_le_right _ _)))
    simpa [add_sub_cancel_left, hnorm] using this
  simpa using norm_integral_le_of_norm_le_const (μ := sphereMeasure E) (Eventually.of_forall hb)

/-- The average of a function that is continuous at `x₀` and on a punctured neighbourhood is
right-continuous at `r = 0`. -/
theorem continuousWithinAt_sphericalAvg_zero [Nontrivial E] {f : E → F} {x₀ : E}
    (hf : ContinuousAt f x₀) (hc : ∀ᶠ x in 𝓝[≠] x₀, ContinuousAt f x) :
    ContinuousWithinAt (sphericalAvg f x₀) (Ici 0) 0 := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hδ₁c⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hc)
  obtain ⟨δ₂, hδ₂, hδ₂f⟩ := Metric.continuousAt_iff.mp hf (ε / 2) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {r} hr hrd => ?_⟩
  rw [sphericalAvg_zero]
  rw [Real.dist_eq, sub_zero] at hrd
  rcases (mem_Ici.mp hr).eq_or_lt with h0 | hpos
  · subst h0; simp [hε]
  rw [abs_of_pos hpos] at hrd
  have hdist : ∀ ω : sphere (0 : E) 1, dist (x₀ + r • (ω : E)) x₀ = r := fun ω => by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hpos,
      norm_eq_of_mem_sphere, mul_one]
  have hcont : Continuous fun ω : sphere (0 : E) 1 => f (x₀ + r • (ω : E)) := by
    refine continuous_iff_continuousAt.mpr fun ω => ?_
    have hx : ContinuousAt f (x₀ + r • (ω : E)) := by
      refine hδ₁c ((hdist ω).trans_lt (hrd.trans_le (min_le_left _ _))) ?_
      intro h
      have := hdist ω
      rw [h, dist_self] at this
      exact hpos.ne this
    exact ContinuousAt.comp (g := f) hx
      (by fun_prop : ContinuousAt (fun ω : sphere (0 : E) 1 => x₀ + r • (ω : E)) ω)
  have hint := integrable_of_continuous_sphere hcont
  have heq : sphericalAvg f x₀ r - f x₀ = ∫ ω, (f (x₀ + r • (ω : E)) - f x₀) ∂sphereMeasure E := by
    rw [integral_sub hint (integrable_const _), integral_const]; simp [sphericalAvg]
  rw [dist_eq_norm, heq]
  have hb : ∀ ω : sphere (0 : E) 1, ‖f (x₀ + r • (ω : E)) - f x₀‖ ≤ ε / 2 := fun ω => by
    have := hδ₂f ((hdist ω).trans_lt (hrd.trans_le (min_le_right _ _)))
    rw [dist_eq_norm] at this
    exact this.le
  calc _ ≤ ε / 2 := by
        simpa using
          norm_integral_le_of_norm_le_const (μ := sphereMeasure E) (Eventually.of_forall hb)
    _ < ε := by linarith

end ForMathlib
