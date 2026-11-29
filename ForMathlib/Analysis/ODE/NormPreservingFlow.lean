/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import ForMathlib.Analysis.ODE.NormPreserving

/-!
# A norm-preserving flow from separate time and state hypotheses

## Main results

* `norm_preserving_flow` includes strong time continuity of the derivative.
  Statement pending approval.
-/

namespace ForMathlib

open Filter Set Topology Metric
open scoped InnerProductSpace

private theorem joint_continuous_of_time_and_local_lipschitz {Y : Type*} [NormedAddCommGroup Y] (F : ℝ → Y → Y)
    (hl : ∀ R : ℝ, ∃ K ≥ 0, ∀ t (x y : Y), ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖F t x - F t y‖ ≤ K * ‖x - y‖)
    (ht : ∀ x u, Tendsto (fun t => ‖F t x - F u x‖) (𝓝 u) (𝓝 0)) :
    Continuous fun p : ℝ × Y => F p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨u, y⟩ => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  obtain ⟨K, _, hk⟩ := hl (‖y‖ + 1)
  have hd : Tendsto (fun p : ℝ × Y => ‖p.2 - y‖) (𝓝 (u, y)) (𝓝 0) := by
    simpa using ((show Continuous (fun p : ℝ × Y => p.2) from continuous_snd).sub
      (continuous_const (y := y))).norm.tendsto (u, y)
  have hevt : ∀ᶠ p : ℝ × Y in 𝓝 (u, y), ‖p.2‖ ≤ ‖y‖ + 1 :=
    (continuous_snd.norm.tendsto (u, y)).eventually
      (eventually_le_nhds (show ‖y‖ < ‖y‖ + 1 by linarith))
  have hfixed : Tendsto (fun p : ℝ × Y => ‖F p.1 y - F u y‖) (𝓝 (u, y)) (𝓝 0) :=
    (ht y u).comp continuous_fst.continuousAt
  have hlim : Tendsto (fun p : ℝ × Y => K * ‖p.2 - y‖ + ‖F p.1 y - F u y‖)
      (𝓝 (u, y)) (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hd.const_mul K).add hfixed
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [hevt] with p hp
  have htri := dist_triangle (F p.1 p.2) (F p.1 y) (F u y)
  simp only [dist_eq_norm] at htri
  exact htri.trans (add_le_add (hk p.1 p.2 y hp (by linarith)) le_rfl)

/-- A state-Lipschitz, time-continuous skew field has a global C¹ solution
on each finite interval and preserves the norm. -/
theorem norm_preserving_flow {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [FiniteDimensional ℂ Y] (F : ℝ → Y → Y)
    (hl : ∀ R : ℝ, ∃ K ≥ 0, ∀ t (x y : Y), ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖F t x - F t y‖ ≤ K * ‖x - y‖)
    (ht : ∀ x u, Tendsto (fun t => ‖F t x - F u x‖) (𝓝 u) (𝓝 0))
    (hsk : ∀ t x, (inner ℂ x (F t x)).re = 0) {T : ℝ} (hT : 0 ≤ T) (x₀ : Y) :
    ∃ ψ : ℝ → Y, ψ 0 = x₀ ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (F t (ψ t)) (Icc 0 T) t) ∧
      ContinuousOn (fun t => F t (ψ t)) (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, ‖ψ t‖ = ‖x₀‖) ∧
      ∀ φ : ℝ → Y, φ 0 = x₀ →
        (∀ t ∈ Icc 0 T, HasDerivWithinAt φ (F t (φ t)) (Icc 0 T) t) →
        ∀ t ∈ Icc 0 T, φ t = ψ t := by
  have hcont := joint_continuous_of_time_and_local_lipschitz F hl ht
  have hlip : ∀ R : ℝ, ∃ K : NNReal, ∀ t ∈ Icc 0 T, LipschitzOnWith K (F t) (closedBall 0 R) := by
    intro R
    obtain ⟨K, hK, hk⟩ := hl R
    refine ⟨⟨K, hK⟩, fun t _ => LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
    change dist (F t x) (F t y) ≤ K * dist x y
    rw [dist_eq_norm, dist_eq_norm]
    exact hk t x y (mem_closedBall_zero_iff.1 hx) (mem_closedBall_zero_iff.1 hy)
  obtain ⟨ψ, hinit, hd, hu⟩ :=
    ForMathlib.exists_unique_global_of_norm_preserving (F := F) hcont hT hlip hsk x₀
  have hc : ContinuousOn ψ (Icc 0 T) := fun t ht => (hd t ht).continuousWithinAt
  have hc' : ContinuousOn (fun t => F t (ψ t)) (Icc 0 T) :=
    hcont.comp_continuousOn (continuousOn_id.prodMk hc)
  refine ⟨ψ, hinit, hd, hc', ?_, hu⟩
  intro t htime
  have h := ForMathlib.norm_sq_const_of_norm_preserving (F := F) hsk hd t htime
  rw [hinit] at h
  simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt h

end ForMathlib
