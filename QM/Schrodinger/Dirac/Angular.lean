/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Schrodinger.Dirac.Circle
import QM.Schrodinger.Dirac.Rotation
import QM.Schrodinger.Dirac.Core

/-! # Averaging the circle estimate over all coordinate orbits -/

noncomputable section

open MeasureTheory Filter Set Topology SchwartzMap LineDeriv
open scoped SchwartzMap InnerProductSpace ContDiff LineDeriv Real ComplexConjugate

namespace QM.Schrodinger.Dirac

private lemma average {j k : Fin 3} (h : j ≠ k) (b : X → ℝ)
    (hc : Continuous b) (hi : Integrable b)
    (hp : ∀ x, 0 ≤ ∫ t in (0 : ℝ)..2 * π, b (turn j k t x)) :
    0 ≤ ∫ x, b x := by
  let μ := volume.restrict (Ioc 0 (2 * π))
  have he : Integrable (Function.uncurry (fun t x ↦ b (turn j k t x))) (μ.prod volume) := by
    refine (integrable_prod_iff (hc.comp (turn_cont j k)).aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact Eventually.of_forall fun t ↦
        (turnEquiv h t).measurePreserving.integrable_comp_of_integrable hi
    change Integrable (fun t ↦ ∫ x, ‖b (turn j k t x)‖) μ
    have hu (t : ℝ) : (∫ x, ‖b (turn j k t x)‖) = ∫ x, ‖b x‖ :=
      turn_integral h t (fun x ↦ ‖b x‖)
    simp_rw [hu]
    exact integrable_const _
  have ht : 0 ≤ 2 * π := by positivity
  have hn : 0 ≤ ∫ t in (0 : ℝ)..2 * π, ∫ x, b (turn j k t x) := by
    rw [intervalIntegral.integral_of_le ht, integral_integral_swap he]
    apply integral_nonneg
    intro x
    have hh := hp x
    rw [intervalIntegral.integral_of_le ht] at hh
    exact hh
  simp_rw [turn_integral h, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hn
  exact nonneg_of_mul_nonneg_right hn (by positivity)

lemma outside {f : core} {x : X} (hx : x ∉ tsupport (⇑f.val)) :
    f.val x = 0 ∧ fderiv ℝ (⇑f.val) x = 0 := by
  have h := notMem_tsupport_iff_eventuallyEq.mp hx
  exact ⟨h.eq_of_nhds, h.fderiv_eq.trans (fderiv_const_apply _)⟩

lemma core_vanish (f : core) :
    ∀ᶠ x in 𝓝 (0 : X), f.val x = 0 ∧ fderiv ℝ (⇑f.val) x = 0 := by
  have he : ⇑f.val =ᶠ[𝓝 (0 : X)] fun _ ↦ 0 := f.property.2
  filter_upwards [he, he.fderiv (𝕜 := ℝ)] with x a b
  exact ⟨a, b.trans (fderiv_const_apply _)⟩

lemma core_weight (f : core) (b : X → ℝ)
    (hc : ∀ x, x ≠ 0 → ContinuousAt b x)
    (hz : ∀ x, f.val x = 0 → fderiv ℝ (⇑f.val) x = 0 → b x = 0) :
    Continuous b ∧ Integrable b := by
  have hb : Continuous b := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x = 0
    · subst x
      apply (continuousAt_const (y := 0)).congr_of_eventuallyEq
      filter_upwards [core_vanish f] with x h
      exact hz x h.1 h.2
    exact hc x hx
  exact ⟨hb, hb.integrable_of_hasCompactSupport
    (HasCompactSupport.intro f.property.1.isCompact fun x hx ↦
      hz x (outside hx).1 (outside hx).2)⟩

/-- Infinitesimal rotation of a test function. -/
def angular (j k : Fin 3) (f : core) (x : X) :=
  fderiv ℝ (⇑f.val) x (tangent j k x)

lemma angular_cont (j k : Fin 3) (f : core) : Continuous (angular j k f) :=
  ((f.val.smooth ⊤).continuous_fderiv (by simp)).clm_apply (by unfold tangent; fun_prop)

/-- Nonnegative angular contribution for an isometric spin transformation. -/
def cost (j k : Fin 3) (A : S →L[ℂ] S) (f : core) (x : X) :=
  (‖angular j k f x‖ ^ 2 - ⟪A (f.val x), angular j k f x⟫_ℝ) / ‖x‖ ^ 2

lemma cost_regular (j k : Fin 3) (A : S →L[ℂ] S) (f : core) :
    Continuous (cost j k A f) ∧ Integrable (cost j k A f) := by
  apply core_weight f
  · intro x hx
    exact (((angular_cont j k f).norm.pow 2).sub
      ((A.continuous.comp f.val.continuous).inner (angular_cont j k f))).continuousAt.div
      (continuous_norm.pow 2).continuousAt (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))
  intro x _ hd
  simp [cost, angular, hd]

theorem angular_bound {j k : Fin 3} (h : j ≠ k) (A : S →L[ℂ] S)
    (ha : ∀ u, ‖A u‖ = ‖u‖) (f : core) : 0 ≤ ∫ x, cost j k A f x := by
  have hb := cost_regular j k A f
  refine average h _ hb.1 hb.2 fun x ↦ ?_
  have ht : Continuous (fun t ↦ turn j k t x) :=
    continuous_iff_continuousAt.mpr fun t ↦ (turn_deriv h x t).continuousAt
  have hg := (angular_cont j k f).comp ht
  have he : ∀ t, HasDerivAt (fun s ↦ f.val (turn j k s x)) (angular j k f (turn j k t x)) t :=
    fun t ↦ f.val.differentiableAt.hasFDerivAt.comp_hasDerivAt t (turn_deriv h x t)
  have hc := circle_bound A ha he hg (by rw [turn_end])
  simp only [cost, turn_norm h]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    (f := fun t ↦ ‖angular j k f (turn j k t x)‖ ^ 2)
    (g := fun t ↦ ⟪A (f.val (turn j k t x)), angular j k f (turn j k t x)⟫_ℝ)
    ((hg.norm.pow 2).intervalIntegrable _ _)
    (((A.continuous.comp (f.val.continuous.comp ht)).inner hg).intervalIntegrable _ _)]
  exact div_nonneg (sub_nonneg.mpr hc) (sq_nonneg _)

end QM.Schrodinger.Dirac
end
