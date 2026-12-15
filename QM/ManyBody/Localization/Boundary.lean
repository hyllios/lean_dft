/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Localization.Joining

/-! # Surface estimate for the mean localization cost across a partition -/

noncomputable section

open MeasureTheory Set Filter
open scoped Real ENNReal

namespace QM.ManyBody.Localization.Interface

variable {ρ σ : Measure X} [IsFiniteMeasure ρ] [IsFiniteMeasure σ] {M : ℝ}

/-- The intensity has density at most M, expressed by domination of measures. -/
def BoundedBy (ρ : Measure X) (M : ℝ) : Prop := ρ ≤ ENNReal.ofReal M • volume

omit [IsFiniteMeasure σ] in
lemma BoundedBy.inner (hs : BoundedBy σ M) (hM : 0 ≤ M) (x : X) :
    Integrable (w x) σ ∧ (∫ y, w x y ∂σ) ≤ M * (32 * π ^ 3) := by
  have hi := (integrable_w x).smul_measure (ENNReal.ofReal_ne_top (r := M))
  refine ⟨hi.mono_measure hs, ?_⟩
  have h := integral_mono_measure hs (ae_of_all _ (w_nonneg x)) hi
  rwa [integral_smul_measure, ENNReal.toReal_ofReal hM, integral_w, smul_eq_mul] at h

lemma BoundedBy.pair (hs : BoundedBy σ M) (hM : 0 ≤ M) :
    Integrable (Function.uncurry w) (ρ.prod σ) := by
  rw [integrable_prod_iff measurable_uncurry_w.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun x ↦ (hs.inner hM x).1, ?_⟩
  apply (integrable_const (μ := ρ) (M * (32 * π ^ 3))).mono'
    measurable_uncurry_w.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  filter_upwards with x
  simp only [Function.uncurry_apply_pair, Real.norm_of_nonneg (w_nonneg _ _)]
  rw [Real.norm_of_nonneg (integral_nonneg (w_nonneg x))]
  exact (hs.inner hM x).2

/-- Only the layer B of points within range of the other cell contributes. -/
theorem boundary {A B C : Set X} (hr : BoundedBy ρ M) (hs : BoundedBy σ M) (hM : 0 ≤ M)
    (ha : ∀ᵐ x ∂ρ, x ∈ A) (hc : ∀ᵐ y ∂σ, y ∈ C)
    (hb : MeasurableSet B) (hf : volume B ≠ ∞)
    (h : ∀ x ∈ A, ∀ y ∈ C, ‖x - y‖ ≤ 1 → x ∈ B) :
    (∫ p, w p.1 p.2 ∂ρ.prod σ) ≤ 32 * π ^ 3 * M ^ 2 * volume.real B := by
  have hi : Integrable (fun p ↦ w p.1 p.2) (ρ.prod σ) := hs.pair hM
  have hρ : ρ.real B ≤ M * volume.real B := by
    have hu : ρ B ≤ ENNReal.ofReal M * volume B := hr B
    have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) hu
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM] at he
  rw [integral_prod _ hi]
  refine (integral_mono_ae hi.integral_prod_left
    ((integrable_const (μ := ρ) (M * (32 * π ^ 3))).indicator hb) ?_).trans ?_
  swap
  · rw [integral_indicator hb, setIntegral_const, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hρ (by positivity)).trans_eq (by ring)
  filter_upwards [ha] with x hx
  by_cases hx' : x ∈ B
  · rw [indicator_of_mem hx']
    exact (hs.inner hM x).2
  rw [indicator_of_notMem hx']
  refine le_of_eq (integral_eq_zero_of_ae ?_)
  filter_upwards [hc] with y hy
  have hd : ¬ ‖x - y‖ ≤ 1 := fun ht ↦ hx' (h x hx y hy ht)
  simp [w, kernel, radialProfile, hd]

/-- The Coulomb kernel of the direct term. -/
def coulomb (x y : X) := ‖x - y‖⁻¹

lemma measurable_coulomb : Measurable (Function.uncurry coulomb) := by
  unfold Function.uncurry coulomb
  fun_prop

lemma coulomb_bound (x y : X) : ‖coulomb x y‖ ≤ 1 + w x y := by
  rw [coulomb, Real.norm_of_nonneg (by positivity)]
  by_cases h : ‖x - y‖ ≤ 1
  · rw [w, kernel, radialProfile, ite_eq_left h]
    have hp : (1 : ℝ) ≤ 8 * π ^ 2 := by nlinarith [Real.pi_gt_three]
    have he := mul_le_mul_of_nonneg_right hp (sq_nonneg ‖x - y‖⁻¹)
    nlinarith [sq_nonneg (‖x - y‖⁻¹ - 1)]
  exact (inv_le_one_of_one_le₀ (not_le.mp h).le).trans (le_add_of_nonneg_right (w_nonneg x y))

lemma BoundedBy.coulomb (hs : BoundedBy σ M) (hM : 0 ≤ M) :
    Integrable (Function.uncurry coulomb) (ρ.prod σ) :=
  ((integrable_const 1).add (hs.pair hM)).mono' measurable_coulomb.aestronglyMeasurable
    (ae_of_all _ fun p ↦ coulomb_bound p.1 p.2)

end QM.ManyBody.Localization.Interface
end
