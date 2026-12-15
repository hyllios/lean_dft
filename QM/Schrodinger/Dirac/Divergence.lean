/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Schrodinger.Dirac.Angular

/-! # Exact integration by parts on the punctured spinor domain -/

noncomputable section

open MeasureTheory Filter Set Topology SchwartzMap LineDeriv
open scoped SchwartzMap InnerProductSpace ContDiff LineDeriv Real ComplexConjugate

namespace QM.Schrodinger.Dirac

/-- The radial field x/|x|². -/
def q (i : Fin 3) (x : X) := x i * (‖x‖ ^ 2)⁻¹

private lemma dq (i : Fin 3) {x : X} (hx : x ≠ 0) :
    fderiv ℝ (q i) x (e i) = (‖x‖ ^ 2)⁻¹ - 2 * (x i) ^ 2 / (‖x‖ ^ 2) ^ 2 := by
  have hn := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have he := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).hasFDerivAt (x := x)
  have hw := (hasDerivAt_inv hn).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq)
  rw [show fderiv ℝ (q i) x = _ from (he.mul hw).fderiv]
  simp [e, EuclideanSpace.inner_single_right]
  ring

lemma divergence {x : X} (hx : x ≠ 0) :
    ∑ i, fderiv ℝ (q i) x (e i) = (‖x‖ ^ 2)⁻¹ := by
  have hn := norm_ne_zero_iff.mpr hx
  have hs : ∑ i, (x i) ^ 2 = ‖x‖ ^ 2 := by
    simpa [Real.norm_eq_abs] using (EuclideanSpace.norm_sq_eq x).symm
  simp_rw [fun i ↦ dq i hx]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div,
    ← Finset.mul_sum, hs]
  norm_num
  field_simp
  ring

private lemma qc (i : Fin 3) {x : X} (hx : x ≠ 0) : ContinuousAt (q i) x := by
  have := norm_ne_zero_iff.mpr hx
  unfold q
  fun_prop (disch := positivity)

private lemma di (i : Fin 3) (f : core) :
    Integrable fun x ↦ fderiv ℝ (q i) x (e i) * ‖f.val x‖ ^ 2 := by
  refine (core_weight f _ ?_ ?_).2
  · intro x hx
    have hu : ∀ᶠ y in 𝓝 x, y ≠ 0 := isOpen_ne.mem_nhds hx
    have hc : ContinuousAt (fun y : X ↦
        (‖y‖ ^ 2)⁻¹ - 2 * (y i) ^ 2 / (‖y‖ ^ 2) ^ 2) x := by
      have := norm_ne_zero_iff.mpr hx
      fun_prop (disch := positivity)
    apply (hc.mul (f.val.continuous.norm.pow 2).continuousAt).congr_of_eventuallyEq
    filter_upwards [hu] with y hy
    rw [dq i hy]
    rfl
  intro x h _
  simp [h]

/-- Twice the radial mixed term in the integrated square. -/
def radial (f : core) (x : X) :=
  ∑ i, q i x * (2 * ⟪f.val x, fderiv ℝ (⇑f.val) x (e i)⟫_ℝ)

private lemma ri (i : Fin 3) (f : core) :
    Integrable fun x ↦ q i x * (2 * ⟪f.val x, fderiv ℝ (⇑f.val) x (e i)⟫_ℝ) := by
  refine (core_weight f _ ?_ ?_).2
  · intro x hx
    apply (qc i hx).mul
    exact (continuous_const.mul (f.val.continuous.inner
      (((f.val.smooth ⊤).continuous_fderiv (by simp)).clm_apply continuous_const))).continuousAt
  intro x h _
  simp [h]

lemma radial_int (f : core) : Integrable (radial f) := integrable_finsetSum _ fun i _ ↦ ri i f

private lemma parts (i : Fin 3) (f : core) :
    (∫ x, q i x * (2 * ⟪f.val x, fderiv ℝ (⇑f.val) x (e i)⟫_ℝ)) =
    -∫ x, fderiv ℝ (q i) x (e i) * ‖f.val x‖ ^ 2 := by
  simp_rw [← fderiv_norm_sq_apply']
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (di i f) ?_ ?_ ?_
    (fun x _ ↦ (hasFDerivAt_norm_sq_apply f.val x).differentiableAt)
  · simp_rw [fderiv_norm_sq_apply']
    exact ri i f
  · apply (core_weight f _ ?_ ?_).2
    · exact fun x hx ↦ (qc i hx).mul (f.val.continuous.norm.pow 2).continuousAt
    intro x h _
    simp [h]
  intro x hx
  have hn : x ≠ 0 := by
    rintro rfl
    refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    filter_upwards [core_vanish f] with x h
    simp [h.1]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).differentiableAt.mul
    (((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq.differentiableAt).inv
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)))

theorem radial_integral (f : core) :
    (∫ x, radial f x) = -∫ x, ‖f.val x‖ ^ 2 / ‖x‖ ^ 2 := by
  unfold radial
  rw [integral_finsetSum _ fun i _ ↦ ri i f]
  simp_rw [parts]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ ↦ di i f]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_ne_zero] with x hx
  rw [← Finset.sum_mul, divergence hx, div_eq_mul_inv, mul_comm]

end QM.Schrodinger.Dirac
end
