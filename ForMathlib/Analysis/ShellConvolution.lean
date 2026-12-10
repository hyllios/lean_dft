/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Convolution of surface measures in three dimensions

The Fourier transform of the surface measure on a sphere determines the density
of the sum of two independent surface elements. The density is locally integrable
even when the two radii agree and the inner edge reaches the origin.

## Main results

* `sphereAreaMeasure_conv_of_fourier` derives the annular density from the sine
  formula for the Fourier transform of unit-sphere area.
-/

@[expose] public section

noncomputable section

namespace MeasureTheory

open Set Metric Real Filter _root_.BoundedContinuousFunction
open scoped ENNReal Topology

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Surface area on a sphere in three dimensions, obtained by scaling unit-sphere area. -/
def sphereAreaMeasure (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (R : ℝ) : Measure E :=
  ENNReal.ofReal (R ^ 2) • (volume : Measure E).toSphere.map
    (fun n : sphere (0 : E) 1 => R • n.val)

instance (R : ℝ) : IsFiniteMeasure (sphereAreaMeasure E R) := by
  unfold sphereAreaMeasure
  exact ⟨by simp [ENNReal.mul_lt_top, measure_lt_top]⟩

/-- Radial density of the convolution, taking value zero on both boundary spheres. -/
def shellOverlapWeight (R S : ℝ) : ℝ → ℝ :=
  (Ioo |R - S| (R + S)).indicator (fun r => 2 * π * R * S / r)

/-- Measurability of the radial shell overlap density. -/
theorem measurable_shellOverlapWeight (R S : ℝ) : Measurable (shellOverlapWeight R S) :=
  (measurable_const.div measurable_id).indicator measurableSet_Ioo

/-- Positivity of the radial shell overlap density. -/
theorem shellOverlapWeight_nonneg {R S : ℝ} (hR : 0 < R) (hS : 0 < S) (r : ℝ) :
    0 ≤ shellOverlapWeight R S r := by
  unfold shellOverlapWeight
  by_cases h : r ∈ Ioo |R - S| (R + S)
  · rw [indicator_of_mem h]
    have := (abs_nonneg (R - S)).trans h.1.le
    positivity
  · simp [h]

/-- The annular density is integrable even when the inner radius vanishes. -/
theorem integrable_shellOverlapWeight (hd : Module.finrank ℝ E = 3) {R S : ℝ} :
    Integrable (fun x : E => shellOverlapWeight R S ‖x‖) := by
  rw [integrable_fun_norm_addHaar volume, hd]
  have hi : IntegrableOn (fun r : ℝ => (2 * π * R * S) * r) (Ioo |R - S| (R + S)) :=
    (continuous_const.mul continuous_id).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  apply (hi.integrable_indicator measurableSet_Ioo).integrableOn.congr_fun _ measurableSet_Ioi
  intro r hr
  have hr' : r ≠ 0 := ne_of_gt hr
  by_cases h : r ∈ Ioo |R - S| (R + S)
  · simp [shellOverlapWeight, h, smul_eq_mul]
    field_simp
  · simp [shellOverlapWeight, h]

/-- Polar integration with the angular integral taken first. -/
theorem integral_polar_three {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (hd : Module.finrank ℝ E = 3) {g : E → F}
    (hg : Integrable g) :
    (∫ x, g x) = ∫ r in Ioi (0 : ℝ), r ^ 2 •
      ∫ n : sphere (0 : E) 1, g (r • n.val) ∂(volume : Measure E).toSphere := by
  let e := (homeomorphUnitSphereProd E).toMeasurableEquiv
  have hm := MeasurePreserving.symm e
    (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  have hcoe : MeasurePreserving (Subtype.val : ({0}ᶜ : Set E) → E)
      (volume.comap Subtype.val) volume :=
    ⟨measurable_subtype_coe, by rw [map_comap_subtype_coe (measurableSet_singleton _).compl,
      restrict_compl_singleton]⟩
  have hp := hcoe.comp hm
  let f := fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) => p.2.val • p.1.val
  have he : Subtype.val ∘ e.symm = f := by
    funext p
    simp [e, f, homeomorphUnitSphereProd_symm_apply_coe]
  rw [he, hd] at hp
  have hint := hp.integrable_comp_of_integrable hg
  calc
    _ = ∫ x, g x ∂(((volume : Measure E).toSphere.prod (Measure.volumeIoiPow 2)).map f) :=
      congrArg (fun μ : Measure E => ∫ x, g x ∂μ) hp.map_eq.symm
    _ = ∫ p, g (f p) ∂((volume : Measure E).toSphere.prod (Measure.volumeIoiPow 2)) :=
      integral_map hp.measurable.aemeasurable (hp.map_eq.symm ▸ hg.aestronglyMeasurable)
    _ = _ := by
      rw [integral_prod_symm (fun p => g (f p)) hint, Measure.volumeIoiPow,
        integral_withDensity_eq_integral_toReal_smul (by fun_prop)
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      simp only [ENNReal.toReal_ofReal (sq_nonneg _), f]
      exact integral_subtype_comap (measurableSet_Ioi (a := (0 : ℝ)))
        (fun r : ℝ => r ^ 2 • ∫ n : sphere (0 : E) 1, g (r • n.val) ∂(volume : Measure E).toSphere)

private theorem integral_annulus_sine {R S a : ℝ} (hR : 0 < R) (hS : 0 < S) (ha : 0 < a) :
    (∫ r in Ioo |R - S| (R + S), Real.sin (r * a)) =
      2 * Real.sin (R * a) * Real.sin (S * a) / a := by
  have hle : |R - S| ≤ R+S := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle,
    eq_div_iff ha.ne', mul_comm _ a, intervalIntegral.mul_integral_comp_mul_right, integral_sin]
  rw [← abs_of_pos ha, ← abs_mul, Real.cos_abs, sub_mul, add_mul, Real.cos_sub, Real.cos_add]
  simp only [abs_of_pos ha]
  ring

/-- If unit-sphere area has the three-dimensional sine transform, the convolution
of the radius-`R` and radius-`S` area measures has density `2πRS/‖x‖` on
`|R - S| < ‖x‖ < R+S`. -/
theorem sphereAreaMeasure_conv_of_fourier (hd : Module.finrank ℝ E = 3)
    (fourier : ∀ (k : E), k ≠ 0 → ∀ r : ℝ, 0 < r →
      (∫ n : sphere (0 : E) 1, innerProbChar k (r • n.val) ∂(volume : Measure E).toSphere) =
        ((4 * π * Real.sin (r * ‖k‖) / (r * ‖k‖) : ℝ) : ℂ))
    {R S : ℝ} (hR : 0 < R) (hS : 0 < S) :
    sphereAreaMeasure E R ∗ sphereAreaMeasure E S =
      volume.withDensity (fun x : E => ENNReal.ofReal (shellOverlapWeight R S ‖x‖)) := by
  let w := shellOverlapWeight R S
  have hw : Measurable (fun x : E => w ‖x‖) :=
    (measurable_shellOverlapWeight R S).comp measurable_norm
  have hi : Integrable (fun x : E => w ‖x‖) := integrable_shellOverlapWeight hd
  have hw0 : ∀ r, 0 ≤ w r := shellOverlapWeight_nonneg hR hS
  let ν := volume.withDensity (fun x : E => ENNReal.ofReal (w ‖x‖))
  have : IsFiniteMeasure ν := ⟨by
    simp only [ν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact ((lintegral_ofReal_ne_top_iff_integrable hw.aestronglyMeasurable
      (ae_of_all _ fun x => hw0 ‖x‖)).2 hi).lt_top⟩
  apply Measure.ext_of_charFun
  change charFun _ = charFun ν
  suffices he : EqOn (charFun (sphereAreaMeasure E R ∗ sphereAreaMeasure E S))
      (charFun ν) ({0}ᶜ : Set E) by
    exact funext fun k => he.closure continuous_charFun continuous_charFun
      ((dense_compl_singleton (0 : E)) k)
  intro k hk
  have hk0 : k ≠ 0 := hk
  have ha := norm_pos_iff.mpr hk0
  have surface (r : ℝ) (hr : 0 < r) :
      charFun (sphereAreaMeasure E r) k =
        ((4 * π * r * Real.sin (r * ‖k‖) / ‖k‖ : ℝ) : ℂ) := by
    rw [charFun_eq_integral_innerProbChar, sphereAreaMeasure, integral_smul_measure,
      ENNReal.toReal_ofReal (sq_nonneg _), integral_map (by fun_prop)
        (innerProbChar k).continuous.aestronglyMeasurable, fourier k hk0 r hr]
    rw [Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_inj]
    field_simp
  rw [charFun_conv, surface R hR, surface S hS, charFun_eq_integral_innerProbChar]
  change _ = ∫ x, innerProbChar k x ∂volume.withDensity (fun x : E => ENNReal.ofReal (w ‖x‖))
  rw [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hw0 _)]
  have hg : Integrable (fun x : E => w ‖x‖ • innerProbChar k x) := by
    apply hi.mono' (hw.aestronglyMeasurable.smul (innerProbChar k).continuous.aestronglyMeasurable)
    filter_upwards with x
    simp [innerProbChar_apply, abs_of_nonneg (hw0 _)]
  rw [integral_polar_three hd hg]
  let c := 8 * π ^ 2 * R * S / ‖k‖
  have hrad (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      r ^ 2 • (∫ n : sphere (0 : E) 1, w ‖r • n.val‖ • innerProbChar k (r • n.val)
        ∂(volume : Measure E).toSphere) =
      (((Ioo |R - S| (R + S)).indicator (fun z => c * Real.sin (z * ‖k‖)) r : ℝ) : ℂ) := by
    have hr' : 0 < r := hr
    simp only [norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere, mul_one, abs_of_pos hr',
      integral_smul, fourier k hk0 r hr']
    by_cases h : r ∈ Ioo |R - S| (R + S)
    · simp only [w, shellOverlapWeight, indicator_of_mem h, Complex.real_smul, ← Complex.ofReal_mul,
        Complex.ofReal_inj]
      dsimp [c]
      field_simp
      ring
    · simp [w, shellOverlapWeight, h]
  rw [setIntegral_congr_fun measurableSet_Ioi hrad, integral_complex_ofReal, setIntegral_indicator
    measurableSet_Ioo, inter_eq_right.mpr (show Ioo |R - S| (R + S) ⊆ Ioi 0 from
      fun _ h => lt_of_le_of_lt (abs_nonneg _) h.1), integral_const_mul,
    integral_annulus_sine hR hS ha, ← Complex.ofReal_mul, Complex.ofReal_inj]
  dsimp [c]
  ring

end MeasureTheory
