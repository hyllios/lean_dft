/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import Mathlib.Algebra.QuadraticDiscriminant
import ForMathlib.Analysis.Sobolev.CompactLipschitz

/-! # Lipschitz amplitudes for nonnegative compactly supported C² densities -/

open scoped Topology

namespace ContDiff
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] {ρ : E → ℝ}

private theorem upper (hs : ContDiff ℝ 2 ρ) (hk : HasCompactSupport ρ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y, ρ y ≤ ρ x + fderiv ℝ ρ x (y - x) + K * ‖y - x‖ ^ 2 := by
  have hc : ContDiff ℝ 1 (fderiv ℝ ρ) := hs.fderiv_right (by norm_num)
  obtain ⟨K, hK⟩ := hc.locallyLipschitz.exists_lipschitzWith_of_hasCompactSupport (hk.fderiv ℝ)
  refine ⟨K, K.coe_nonneg, fun x y ↦ ?_⟩
  have h (z) : ‖fderiv ℝ ρ z - fderiv ℝ ρ x‖ ≤ (K : ℝ) * ‖z - x‖ := by
    simpa only [dist_eq_norm] using hK.dist_le_mul z x
  have he := (convex_closedBall x ‖y - x‖).norm_image_sub_le_of_norm_fderiv_le'
    (𝕜 := ℝ) (f := ρ) (x := x) (y := y) (φ := fderiv ℝ ρ x) (C := (K : ℝ) * ‖y - x‖)
    (fun z _ ↦ hs.differentiable (by norm_num) z)
    (fun z hz ↦ (h z).trans (mul_le_mul_of_nonneg_left
      (show ‖z - x‖ ≤ ‖y - x‖ by simpa [Metric.mem_closedBall, dist_eq_norm] using hz)
        K.coe_nonneg))
    (Metric.mem_closedBall_self (norm_nonneg _)) (by simp [Metric.mem_closedBall, dist_eq_norm])
  rw [Real.norm_eq_abs] at he
  linarith only [(abs_le.mp he).2]

omit [ProperSpace E] in
private lemma sqrt_upper {K : ℝ} (hK : 0 ≤ K) (hn : ∀ x, 0 ≤ ρ x)
    (hu : ∀ x y, ρ y ≤ ρ x + fderiv ℝ ρ x (y - x) + K * ‖y - x‖ ^ 2) (x y : E) :
    √(ρ y) - √(ρ x) ≤ √K * ‖y - x‖ := by
  let v := y - x
  have hp (t : ℝ) :
      0 ≤ K * ‖v‖ ^ 2 * (t * t) + fderiv ℝ ρ x v * t + ρ x := by
    have hh := (hn _).trans (hu x (x + t • v))
    rw [add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs] at hh
    linarith
  have hd := discrim_le_zero hp
  unfold discrim at hd
  have hb : fderiv ℝ ρ x v ≤ 2 * √(ρ x) * (√K * ‖v‖) := by
    apply le_of_sq_le_sq _ (by positivity)
    simp only [mul_pow, Real.sq_sqrt hK, Real.sq_sqrt (hn _)]
    linarith
  rw [sub_le_iff_le_add, Real.sqrt_le_iff]
  refine ⟨by positivity, (hu x y).trans ?_⟩
  rw [add_sq, Real.sq_sqrt (hn x), mul_pow, Real.sq_sqrt hK]
  unfold v at hb
  linarith

/-- The nonnegative square root is Lipschitz, including at the zero set. -/
theorem exists_lipschitzWith_sqrt (hs : ContDiff ℝ 2 ρ) (hk : HasCompactSupport ρ)
    (hn : ∀ x, 0 ≤ ρ x) :
    ∃ K, LipschitzWith K (fun x ↦ √(ρ x)) := by
  obtain ⟨K, hK, hu⟩ := upper hs hk
  refine ⟨⟨√K, Real.sqrt_nonneg _⟩, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
  exact ⟨sqrt_upper hK hn hu y x, by rw [norm_sub_rev]; exact sqrt_upper hK hn hu x y⟩


end
end ContDiff
