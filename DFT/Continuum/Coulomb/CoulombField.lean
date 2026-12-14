/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import Mathlib.MeasureTheory.Function.L2Space
import QM.Schrodinger.Kato.HydrogenCusp

/-!
# Differentiating the Coulomb potential of a density

## Main results

* `hasFDerivAt_coulombIntegral` identifies the derivative with the electrostatic field.
  A uniform inverse-square moment controls the moving singularity.
-/

open Filter Topology MeasureTheory QM.Schrodinger.Kato

namespace DFT.Continuum.Coulomb

/-- Derivative with respect to the centre of a single Coulomb kernel. -/
theorem hasFDerivAt_coulombKernel {r a : R3} (h : r ≠ a) (c : ℝ) :
    HasFDerivAt (fun b => ‖r - b‖⁻¹ * c) (innerSL ℝ ((c / ‖r - a‖ ^ 3) • (r - a))) a := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have hd := (((hasFDerivAt_id (𝕜 := ℝ) a).const_sub r).norm_sq.sqrt (pow_ne_zero 2 hn))
  simp only [id_eq, Real.sqrt_sq (norm_nonneg _)] at hd
  have hi := ((hasDerivAt_inv hn).comp_hasFDerivAt a hd).mul_const c
  convert hi using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro x
  simp
  field_simp
  ring

private lemma ae_ne_centre (a : R3) : ∀ᵐ r ∂volume, r ≠ a := by
  rw [ae_iff]
  simp

private lemma kernel_diff {a b r : R3} (ha : r ≠ a) (hb : r ≠ b) {c : ℝ} (hc : 0 ≤ c) :
    ‖‖r - b‖⁻¹ * c - ‖r - a‖⁻¹ * c‖ ≤ ‖b - a‖ * (‖r - a‖⁻¹ * ‖r - b‖⁻¹ * c) := by
  have h1 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr ha)
  have h2 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hb)
  have h := abs_norm_sub_norm_le (r - a) (r - b)
  rw [show r - a - (r - b) = b - a by abel] at h
  rw [show ‖r - b‖⁻¹ * c - ‖r - a‖⁻¹ * c =
    (‖r - a‖ - ‖r - b‖) * (‖r - a‖⁻¹ * ‖r - b‖⁻¹ * c) by field_simp,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ ‖r - a‖⁻¹ * ‖r - b‖⁻¹ * c by positivity)]
  exact mul_le_mul_of_nonneg_right h (by positivity)

variable {ρ : R3 → ℝ} {B : ℝ}

/-- The inverse-square integral used in the Hardy estimate. -/
noncomputable def squareWeight (ρ : R3 → ℝ) (a r : R3) := (‖r - a‖⁻¹) ^ 2 * ρ r

private lemma mixed_le (a b r : R3) (hc : 0 ≤ ρ r) {t : ℝ} (ht : 0 < t) :
    ‖r - a‖⁻¹ * ‖r - b‖⁻¹ * ρ r ≤ t⁻¹ * squareWeight ρ a r + t * squareWeight ρ b r := by
  unfold squareWeight
  rw [← mul_assoc, ← mul_assoc, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ hc
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add, ← mul_assoc t t⁻¹, mul_inv_cancel₀ ht.ne']
  nlinarith [sq_nonneg (‖r - a‖⁻¹ - t * ‖r - b‖⁻¹), sq_nonneg (t * ‖r - b‖⁻¹)]

/-- Assumptions on the density used to move the centre in its Coulomb integral. -/
structure CoulombMoment (ρ : R3 → ℝ) (B : ℝ) : Prop where
  nonneg : ∀ r, 0 ≤ ρ r
  integrable : Integrable ρ
  square : ∀ a, Integrable (squareWeight ρ a)
  bound : ∀ a, (∫ r, squareWeight ρ a r) ≤ B

namespace CoulombMoment

theorem kernel (h : CoulombMoment ρ B) (a : R3) :
    Integrable fun r => ‖r - a‖⁻¹ * ρ r := by
  refine (h.integrable.add (h.square a)).mono'
    ((((measurable_id.sub measurable_const).norm.inv).aestronglyMeasurable).mul
      h.integrable.aestronglyMeasurable) (Eventually.of_forall fun r => ?_)
  have hr := h.nonneg r
  change ‖‖r - a‖⁻¹ * ρ r‖ ≤ ρ r + (‖r - a‖⁻¹) ^ 2 * ρ r
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg (‖r - a‖⁻¹ - 1)) hr, mul_nonneg (sq_nonneg ‖r - a‖⁻¹) hr]

theorem variation (h : CoulombMoment ρ B) (a b : R3) :
    |(∫ r, ‖r - b‖⁻¹ * ρ r) - ∫ r, ‖r - a‖⁻¹ * ρ r| ≤ ‖b - a‖ * (B + B) := by
  rw [← integral_sub (h.kernel b) (h.kernel a), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    (((h.square a).add (h.square b)).const_mul ‖b - a‖) ?_).trans ?_
  · filter_upwards [ae_ne_centre a, ae_ne_centre b] with r ha hb
    refine (kernel_diff ha hb (h.nonneg r)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    simpa using mixed_le a b r (h.nonneg r) one_pos
  · simp only [Pi.add_apply, integral_const_mul, integral_add (h.square a) (h.square b)]
    exact mul_le_mul_of_nonneg_left (add_le_add (h.bound a) (h.bound b)) (norm_nonneg _)

private lemma norm_field (h : CoulombMoment ρ B) (a r : R3) :
    ‖(ρ r / ‖r - a‖ ^ 3) • (r - a)‖ = squareWeight ρ a r := by
  have := h.nonneg r
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  unfold squareWeight
  by_cases hn : ‖r - a‖ = 0
  · simp [hn]
  field_simp

theorem field (h : CoulombMoment ρ B) (a : R3) :
    Integrable fun r => (ρ r / ‖r - a‖ ^ 3) • (r - a) := by
  refine (h.square a).mono' ?_ (Eventually.of_forall fun r => (h.norm_field a r).le)
  have hm : Measurable fun r : R3 => ‖r - a‖ ^ 3 :=
    (measurable_id.sub measurable_const).norm.pow_const 3
  exact (h.integrable.aemeasurable.div hm.aemeasurable).aestronglyMeasurable.smul
    (measurable_id.sub measurable_const).aestronglyMeasurable

end CoulombMoment

-- Truncating at a fixed integrable majorant costs at most t B uniformly
-- in the moving centre b. The truncated integrals converge by domination.
private lemma moving_limit (h : CoulombMoment ρ B) (a : R3) (f : R3 → R3 → ℝ)
    (hi : ∀ b, Integrable (f b)) (hn : ∀ b r, 0 ≤ f b r)
    (hl : ∀ᵐ r ∂volume, Tendsto (fun b => f b r) (𝓝 a) (𝓝 0))
    (hb : ∀ b, ∀ t : ℝ, 0 < t → ∀ᵐ r ∂volume, f b r ≤
      (1 + t⁻¹) * squareWeight ρ a r + t * squareWeight ρ b r) :
    Tendsto (fun b => ∫ r, f b r) (𝓝 a) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hB : 0 ≤ B := (integral_nonneg (fun r => mul_nonneg (sq_nonneg _) (h.nonneg r))).trans
    (h.bound a)
  let t := ε / (2 * (B + 1))
  have ht : 0 < t := by unfold t; positivity
  have htB : t * B < ε / 2 := by
    unfold t
    field_simp
    linarith
  let g (r : R3) := (1 + t⁻¹) * squareWeight ρ a r
  have hg : Integrable g := (h.square a).const_mul _
  have hg0 (r) : 0 ≤ g r :=
    mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (h.nonneg r))
  let m (b r : R3) := min (f b r) (g r)
  have hm (b) : Integrable (m b) := (hi b).inf hg
  have hm0 (b r) : 0 ≤ m b r := le_min (hn b r) (hg0 r)
  have lim : Tendsto (fun b => ∫ r, m b r) (𝓝 a) (𝓝 0) := by
    rw [← integral_zero R3 ℝ (μ := volume)]
    apply tendsto_integral_filter_of_dominated_convergence g
      (Eventually.of_forall fun b => (hm b).aestronglyMeasurable) _ hg
    · filter_upwards [hl] with r hr
      simpa only [min_eq_left (hg0 r)] using hr.min (tendsto_const_nhds (x := g r))
    · exact Eventually.of_forall fun b => Eventually.of_forall fun r => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hm0 b r)]
        exact min_le_right _ _
  filter_upwards [lim.eventually (gt_mem_nhds (half_pos hε))] with b hsmall
  have hh := integral_mono_ae (hi b) ((hm b).add ((h.square b).const_mul t)) (by
    filter_upwards [hb b t ht] with r hr
    change f b r ≤ min (f b r) (g r) + t * squareWeight ρ b r
    rw [← min_add_add_right]
    exact le_min (le_add_of_nonneg_right
      (mul_nonneg ht.le (mul_nonneg (sq_nonneg _) (h.nonneg r)))) hr)
  simp only [Pi.add_apply, integral_add (hm b) ((h.square b).const_mul t), integral_const_mul] at hh
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (hn b))]
  linarith [mul_le_mul_of_nonneg_left (h.bound b) ht.le]

/-- The Fréchet derivative is the field of the density. A uniform Hardy
bound allows the Coulomb pole to move in any direction. -/
theorem hasFDerivAt_coulombIntegral (h : CoulombMoment ρ B) (a : R3) :
    HasFDerivAt (fun b => ∫ r, ‖r - b‖⁻¹ * ρ r)
      (innerSL ℝ (∫ r, (ρ r / ‖r - a‖ ^ 3) • (r - a))) a := by
  let F (r : R3) := (ρ r / ‖r - a‖ ^ 3) • (r - a)
  let k (b r : R3) := ‖r - b‖⁻¹ * ρ r
  let f (b r : R3) := ‖b - a‖⁻¹ * ‖k b r - k a r - inner ℝ (b - a) (F r)‖
  have hi (b : R3) : Integrable (fun r => inner ℝ (b - a) (F r)) :=
    (h.field a).const_inner _
  have hn (b r) : 0 ≤ f b r := by unfold f; positivity
  have lim : Tendsto (fun b => ∫ r, f b r) (𝓝 a) (𝓝 0) := by
    refine moving_limit h a f (fun b =>
      (((h.kernel b).sub (h.kernel a)).sub (hi b)).norm.const_mul _) hn ?_ ?_
    · filter_upwards [ae_ne_centre a] with r hr
      have hd := hasFDerivAt_iff_tendsto.mp (hasFDerivAt_coulombKernel hr (ρ r))
      simp only [innerSL_apply_apply, real_inner_comm (_ - a) _] at hd
      exact hd
    intro b t ht
    filter_upwards [ae_ne_centre a, ae_ne_centre b] with r ha hb
    have h1 := (kernel_diff ha hb (h.nonneg r)).trans
      (mul_le_mul_of_nonneg_left (mixed_le a b r (h.nonneg r) ht) (norm_nonneg _))
    have h2 := norm_inner_le_norm (𝕜 := ℝ) (b - a) (F r)
    rw [show ‖F r‖ = _ from h.norm_field a r] at h2
    by_cases hba : b = a
    · subst b
      have hr := h.nonneg r
      simp only [f, sub_self, norm_zero, inv_zero, zero_mul, squareWeight]
      positivity
    unfold f
    rw [inv_mul_le_iff₀ (norm_sub_pos_iff.mpr hba)]
    apply (norm_sub_le _ _).trans
    apply (add_le_add h1 h2).trans
    exact le_of_eq (by ring)
  apply hasFDerivAt_iff_tendsto.mpr
  refine squeeze_zero' (Eventually.of_forall fun b => by positivity)
    (Eventually.of_forall fun b => ?_) lim
  erw [innerSL_apply_apply, real_inner_comm, ← integral_inner (h.field a),
    ← integral_sub (h.kernel b) (h.kernel a), ← integral_sub ((h.kernel b).sub (h.kernel a)) (hi b)]
  unfold f
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)

end DFT.Continuum.Coulomb
