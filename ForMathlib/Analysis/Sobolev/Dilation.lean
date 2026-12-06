/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import ForMathlib.Analysis.Sobolev.Translation
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Dilations of square-integrable functions and their weak derivatives

## Main results

* `MeasureTheory.Lp.norm_dilate_sq` is the change of variables for the squared L² norm.
* `MeasureTheory.HasL2DirectionalDerivative.dilate` is the weak chain rule for a dilation.
-/

noncomputable section

namespace MeasureTheory

open scoped ContDiff
open Filter

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma memLp_dilate {γ : ℝ} (hγ : 0 < γ) (c : ℝ) (u : Lp H 2 μ) :
    MemLp (fun x : E => c • u (γ • x)) 2 μ := by
  apply MemLp.const_smul
  apply (memLp_two_iff_integrable_sq_norm _).2
  · exact ((Lp.memLp u).integrable_norm_pow (p := 2) two_ne_zero).comp_smul hγ.ne'
  · exact (Lp.aestronglyMeasurable u).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul μ hγ.ne')

/-- Pullback by a positive scalar dilation, with a real amplitude. -/
def Lp.dilate {γ : ℝ} (hγ : 0 < γ) (c : ℝ) (u : Lp H 2 μ) : Lp H 2 μ :=
  (memLp_dilate hγ c u).toLp _

theorem Lp.dilate_ae {γ : ℝ} (hγ : 0 < γ) (c : ℝ) (u : Lp H 2 μ) :
    Lp.dilate hγ c u =ᵐ[μ] fun x => c • u (γ • x) := (memLp_dilate hγ c u).coeFn_toLp

theorem Lp.dilate_inv {γ c : ℝ} (hγ : 0 < γ) (hc : c ≠ 0) (u : Lp H 2 μ) :
    Lp.dilate (inv_pos.mpr hγ) c⁻¹ (Lp.dilate hγ c u) = u := by
  apply Lp.ext
  filter_upwards [Lp.dilate_ae (inv_pos.mpr hγ) c⁻¹ (Lp.dilate hγ c u),
    (Measure.quasiMeasurePreserving_smul μ (inv_ne_zero hγ.ne')).ae (Lp.dilate_ae hγ c u)]
    with x hx hy
  simpa [hy, smul_smul, hc, hγ.ne'] using hx

theorem Lp.norm_dilate_sq {γ : ℝ} (hγ : 0 < γ) (c : ℝ) (u : Lp H 2 μ) :
    ‖Lp.dilate hγ c u‖ ^ 2 = c ^ 2 * (γ ^ Module.finrank ℝ E)⁻¹ * ‖u‖ ^ 2 := by
  have intNorm (v : Lp H 2 μ) : (∫ x, ‖v x‖ ^ 2 ∂μ) = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (x := v), L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  rw [← intNorm, ← intNorm]
  calc
    _ = ∫ x, c ^ 2 * ‖u (γ • x)‖ ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.dilate_ae hγ c u] with x hx
      simp [hx, norm_smul, mul_pow, Real.norm_eq_abs]
    _ = _ := by
      rw [integral_const_mul,
        Measure.integral_comp_smul_of_nonneg μ (fun x => ‖u x‖ ^ 2) γ (hR := hγ.le)]
      simp [mul_assoc]

private lemma pairing_dilate {γ : ℝ} (hγ : 0 < γ) (c : ℝ) (u : Lp H 2 μ) (f : E → H) :
    (∫ x, inner ℝ (f x) (Lp.dilate hγ c u x) ∂μ) =
      (c * (γ ^ Module.finrank ℝ E)⁻¹) * ∫ x, inner ℝ (f (γ⁻¹ • x)) (u x) ∂μ := by
  let g := fun x => inner ℝ (f (γ⁻¹ • x)) (u x)
  calc
    _ = ∫ x, c * g (γ • x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.dilate_ae hγ c u] with x hx
      simp [hx, g, real_inner_smul_right, smul_smul, hγ.ne']
    _ = _ := by
      rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg μ g γ (hR := hγ.le)]
      simp [g, mul_assoc]

/-- Dilation of a weak derivative gains one factor of the coordinate scale. -/
theorem HasL2DirectionalDerivative.dilate {w : E} {u v : Lp H 2 μ}
    (hv : HasL2DirectionalDerivative w u v) {γ : ℝ} (hγ : 0 < γ) (c : ℝ) :
    HasL2DirectionalDerivative w (Lp.dilate hγ c u) (Lp.dilate hγ (γ * c) v) := by
  intro φ hφ hc
  let A : E →L[ℝ] E := γ⁻¹ • ContinuousLinearMap.id ℝ E
  have hd (x : E) : fderiv ℝ (φ ∘ A) x w = γ⁻¹ • fderiv ℝ φ (γ⁻¹ • x) w := by
    rw [fderiv_comp _ (hφ.differentiable (by simp) _) A.differentiableAt, A.fderiv]
    simp [A]
  have hw := hv (φ ∘ A) (hφ.comp A.contDiff)
    (hc.comp_homeomorph (Homeomorph.smul (Units.mk0 γ⁻¹ (inv_ne_zero hγ.ne'))))
  simp_rw [hd, real_inner_smul_left] at hw
  rw [integral_const_mul] at hw
  rw [pairing_dilate, pairing_dilate]
  change γ⁻¹ * _ = -(∫ x, inner ℝ (φ (γ⁻¹ • x)) (v x) ∂μ) at hw
  field_simp at hw
  simp only [one_div] at hw
  linear_combination c * (γ ^ Module.finrank ℝ E)⁻¹ * hw

end MeasureTheory
