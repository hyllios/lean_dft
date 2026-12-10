/-
Copyright (c) 2026 Tom Ole Diem and lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem, lean_dft contributors
-/
module

public import PhyslibAlpha.Mathematics.Geometry.Sphere.Fourier
import Mathlib.Analysis.Complex.Isometry

/-!
# Height and azimuth coordinates for sphere area

## Main results

* `integral_sphere_height_azimuth` expresses unit-sphere area in height and azimuth.
* `integral_height_azimuth_shell` gives the corresponding formula on a translated sphere.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Metric
open scoped ENNReal Pointwise

namespace QM.ManyBody

private abbrev C₂ := sphere (0 : Space 2) 1
private abbrev σ₂ := (volume : Measure (Space 2)).toSphere
private abbrev splitAxis := Space.slice (0 : Fin 3)
private abbrev plane := (Space.basis (d := 2)).repr.trans Complex.orthonormalBasisOneI.repr.symm

private def turn (n : C₂) : Space 2 ≃ₗᵢ[ℝ] Space 2 :=
  (plane.trans (rotation (⟨plane n.val, by
    change plane n.val ∈ sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, plane.norm_map]; simp⟩ : Circle))).trans plane.symm

private def axialTurn (n : C₂) : Space 3 ≃ₗᵢ[ℝ] Space 3 :=
  let e := (splitAxis.toLinearEquiv.trans
    ((LinearEquiv.refl ℝ ℝ).prodCongr (turn n).toLinearEquiv)).trans splitAxis.symm.toLinearEquiv
  { e with
    norm_map' := by
      intro x
      obtain ⟨⟨z,y⟩,rfl⟩ := splitAxis.symm.surjective x
      change ‖splitAxis.symm ((splitAxis (splitAxis.symm (z,y))).1,
        turn n (splitAxis (splitAxis.symm (z,y))).2)‖ = _
      simp [splitAxis, Space.norm_slice_symm_eq] }

private def circleTurn (U : Space 2 ≃ₗᵢ[ℝ] Space 2) : C₂ ≃ₜ C₂ where
  toFun n := ⟨U n.val, by simp⟩
  invFun n := ⟨U.symm n.val, by simp⟩
  left_inv n := Subtype.ext (U.symm_apply_apply _)
  right_inv n := Subtype.ext (U.apply_symm_apply _)
  continuous_toFun := (U.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (U.symm.continuous.comp continuous_subtype_val).subtype_mk _

-- The cone formula for surface area transports planar volume under isometries.
private lemma circleTurn_preserving (U : Space 2 ≃ₗᵢ[ℝ] Space 2) :
    MeasurePreserving (circleTurn U) σ₂ σ₂ := by
  refine ⟨(circleTurn U).continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (circleTurn U).continuous.measurable hs, Measure.toSphere_apply' _
    ((circleTurn U).continuous.measurable hs), Measure.toSphere_apply' _ hs]
  congr 1
  let cone (s : Set C₂) := Ioo (0:ℝ) 1 • (Subtype.val '' s : Set (Space 2))
  have he : cone ((circleTurn U) ⁻¹' s) = U ⁻¹' cone s := by
    ext x
    constructor
    · rintro ⟨r, hr, _, ⟨n, hn, rfl⟩, rfl⟩
      exact ⟨r, hr, U n.val, ⟨circleTurn U n, hn, rfl⟩, by simp⟩
    · rintro ⟨r, hr, _, ⟨n, hn, rfl⟩, hx⟩
      refine ⟨r, hr, U.symm n.val, ⟨(circleTurn U).symm n, ?_, rfl⟩, ?_⟩
      · simpa only [mem_preimage, Homeomorph.apply_symm_apply] using hn
      · apply U.injective
        simpa using hx
  change volume (cone _) = volume (cone s)
  rw [he]
  exact U.measurePreserving.measure_preimage_equiv (f := U.toHomeomorph.toMeasurableEquiv) _

private lemma circle_mass : σ₂.real univ = 2*π := by
  rw [Measure.real, Measure.toSphere_apply_univ, Space.volume_metricBall_two, Space.finrank_eq_dim]
  simp [ENNReal.toReal_mul, Real.pi_pos.le]

private lemma average_turn (g : Space 2 → ℝ) (y : Space 2) :
    (∫ n : C₂, g (turn n y) ∂σ₂) = ∫ n : C₂, g (‖y‖ • n.val) ∂σ₂ := by
  by_cases hy : y = 0
  · simp [hy]
  let m : C₂ := ⟨‖y‖⁻¹ • y, by simp [norm_smul, norm_ne_zero_iff.mpr hy]⟩
  have he : y = ‖y‖ • m.val := by simp [m, smul_smul, norm_ne_zero_iff.mpr hy]
  have h (n : C₂) : turn n y = ‖y‖ • ((circleTurn (turn m) n).val) := by
    conv_lhs => rw [he, map_smul]
    congr 1
    change plane.symm (plane n.val * plane m.val) = plane.symm (plane m.val * plane n.val)
    rw [mul_comm]
  simp_rw [h]
  exact (circleTurn_preserving (turn m)).integral_comp (circleTurn _).measurableEmbedding
    (fun n => g (‖y‖ • n.val))

/-- Unit-sphere area is Lebesgue measure in axial height times unit-circle
area in azimuth, including for continuous tests depending on both variables. -/
theorem integral_sphere_height_azimuth (g : Space 3 → ℝ) (hg : Continuous g) :
    (∫ x : Sphere3.Sph, g x.val ∂Sphere3.sphereMeasure) =
      ∫ z in (-1:ℝ)..1, ∫ n : sphere (0 : Space 2) 1,
        g ((Space.slice (0 : Fin 3)).symm (z, sqrt (1-z^2) • n.val))
          ∂(volume : Measure (Space 2)).toSphere := by
  let F (x : Sphere3.Sph) (n : C₂) := g (axialTurn n x.val)
  have hc : Continuous (Function.uncurry F) := by
    change Continuous (fun p : Sphere3.Sph × C₂ => g (splitAxis.symm
      ((splitAxis p.1.val).1, plane.symm (plane p.2.val * plane (splitAxis p.1.val).2))))
    fun_prop
  have hi : Integrable (Function.uncurry F) (Sphere3.sphereMeasure.prod σ₂) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let A (z : ℝ) := ∫ n : C₂, g (splitAxis.symm (z, sqrt (1-z^2) • n.val)) ∂σ₂
  have hA : Continuous A := by
    have hc' : Continuous (Function.uncurry fun (z : ℝ) (n : C₂) =>
        g (splitAxis.symm (z, sqrt (1-z^2) • n.val))) := by
      unfold Function.uncurry; fun_prop
    simpa [A] using continuous_parametric_integral_of_continuous (μ := σ₂) hc'
      (s := univ) isCompact_univ
  have point (x : Sphere3.Sph) : ∫ n : C₂, F x n ∂σ₂ = A (x.val 0) := by
    let y := (splitAxis x.val).2
    have hsplit : splitAxis.symm (x.val 0, y) = x.val := splitAxis.symm_apply_apply _
    have hn := Space.norm_slice_symm_eq (0 : Fin 3) (x.val 0) y
    change ‖splitAxis.symm (x.val 0,y)‖ = _ at hn
    rw [hsplit, norm_eq_of_mem_sphere, Real.norm_eq_abs, sq_abs] at hn
    have hy : ‖y‖ = sqrt (1-(x.val 0)^2) := by
      have hh := Real.sq_sqrt (by positivity : 0 ≤ (x.val 0)^2+‖y‖^2)
      rw [← hn] at hh
      rw [show 1-(x.val 0)^2 = ‖y‖^2 by linarith, Real.sqrt_sq (norm_nonneg _)]
    change (∫ n : C₂, g (splitAxis.symm (x.val 0, turn n y)) ∂σ₂) = _
    have H := average_turn (fun v => g (splitAxis.symm (x.val 0,v))) y
    simpa only [hy] using H
  have invariant (n : C₂) : (∫ x : Sphere3.Sph, F x n ∂Sphere3.sphereMeasure) =
      ∫ x : Sphere3.Sph, g x.val ∂Sphere3.sphereMeasure :=
    (Sphere3.sphereEquiv_measurePreserving (axialTurn n)).integral_comp
      (Sphere3.sphereEquiv _).measurableEmbedding (fun x => g x.val)
  have h := integral_integral_swap hi
  change (∫ x : Sphere3.Sph, (∫ n : C₂, F x n ∂σ₂) ∂Sphere3.sphereMeasure) = _ at h
  simp_rw [point, invariant] at h
  have H := Sphere3.sphereProfile_eq (0 : Fin 3) hA (R := 1) zero_lt_one
  simp only [Sphere3.sphereProfile, one_mul, div_one, smul_eq_mul] at H
  rw [H, integral_const, circle_mass, smul_eq_mul] at h
  exact (mul_left_cancel₀ (by positivity : (2*π:ℝ) ≠ 0) h).symm

/-- The height integral for an axially translated sphere of radius `R`.
The factor `R` converts unit-sphere area to height times azimuth. -/
theorem integral_height_azimuth_shell (g : Space 3 → ℝ) (hg : Continuous g)
    (c : ℝ) {R : ℝ} (hR : 0 < R) :
    (∫ z in Ioo (c-R) (c+R), ∫ n : sphere (0 : Space 2) 1,
      g ((Space.slice (0 : Fin 3)).symm (z, sqrt (R^2-(z-c)^2) • n.val))
        ∂(volume : Measure (Space 2)).toSphere) =
      R * ∫ x : Sphere3.Sph, g ((Space.slice (0 : Fin 3)).symm (c,0) + R • x.val)
        ∂Sphere3.sphereMeasure := by
  let f (z : ℝ) := ∫ n : C₂, g (splitAxis.symm (z, sqrt (R^2-(z-c)^2) • n.val)) ∂σ₂
  have he (u : ℝ) : sqrt (R^2-(R*u+c-c)^2) = R*sqrt (1-u^2) := by
    rw [show R^2-(R*u+c-c)^2 = R^2*(1-u^2) by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hR.le]
  have h := integral_sphere_height_azimuth (fun x => g (splitAxis.symm (c,0) + R • x))
    (by fun_prop)
  rw [h]
  have hp (u : ℝ) : (∫ n : C₂, g (splitAxis.symm (c,0) +
      R • splitAxis.symm (u, sqrt (1-u^2) • n.val)) ∂σ₂) = f (R*u+c) := by
    unfold f
    rw [he]
    apply integral_congr_ae
    filter_upwards with n
    congr 1
    rw [← map_smul, ← map_add]
    congr 1
    ext1
    · change c+R*u = R*u+c
      ring
    · change 0+R • sqrt (1-u^2) • n.val = (R*sqrt (1-u^2)) • n.val
      rw [zero_add, smul_smul]
  change (∫ z in Ioo (c-R) (c+R), f z) = R * ∫ u in (-1:ℝ)..1, _
  simp_rw [hp]
  rw [← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_add, mul_neg_one, mul_one,
    show -R+c = c-R by ring, add_comm R c, intervalIntegral.integral_of_le (by linarith),
    integral_Ioc_eq_integral_Ioo]

end QM.ManyBody
