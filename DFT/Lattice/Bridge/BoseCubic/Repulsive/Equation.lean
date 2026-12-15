/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.BoseCubic.Repulsive.Limit
import QM.ManyBody.Bose.Order

/-!
# Number equation for the repulsive momentum model

## Main results

* `solution` solves the bulk equation for small positive sources.
* `removal` computes the limiting chemical potential and coherent amplitude.
-/

namespace DFT.Lattice.Bridge.BoseCloud.Cubic.Repulsive

open Filter Topology Set Real
noncomputable section
open QM.ManyBody.Bose.Repulsive

variable {β u h : ℝ} (hb : 0 < β) (hu : 0 < u)

/-- Parametrize the prescribed density by its zero-source bulk chemical potential. -/
def target (β u : ℝ) := u / 2 + population β u

private def residual (β u μ : ℝ) := target β u - population β μ

private def drive (β u μ : ℝ) :=
  √(residual β u μ) * (2 * residual β u μ - μ)

def chemical (β u h : ℝ) :=
  Classical.epsilon (fun μ ↦ μ ∈ Icc (u / 2) u ∧ drive β u μ = h)

def order (β u h : ℝ) := √(residual β u (chemical β u h))

include hb hu

omit hu in
private lemma enough {μ : ℝ} (hm : μ ≤ u) : u / 2 ≤ residual β u μ := by
  unfold residual target
  linarith [population_mono hb hm]

theorem solution : ∀ᶠ h in 𝓝[>] (0 : ℝ),
    chemical β u h ∈ Icc (u / 2) u ∧ radius u ≤ order β u h ∧
    order β u h ^ 2 + population β (chemical β u h) = target β u ∧
    order β u h * (2 * order β u h ^ 2 - chemical β u h) = h ∧
    0 < 2 * order β u h ^ 2 - chemical β u h := by
  have hc : Continuous (drive β u) := by
    have hh := population_continuous hb
    unfold drive residual
    fun_prop
  have hl : 0 < drive β u (u / 2) := by
    have he := enough hb (show u / 2 ≤ u by linarith)
    exact mul_pos (sqrt_pos_of_pos (by linarith)) (by linarith)
  have he : drive β u u = 0 := by
    unfold drive residual target
    rw [add_sub_cancel_right, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), sub_self, mul_zero]
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hl)] with h hh ht
  have hh' : 0 < h := hh
  have hx : chemical β u h ∈ Icc (u / 2) u ∧ drive β u (chemical β u h) = h :=
    Classical.epsilon_spec (intermediate_value_Icc' (by linarith : u / 2 ≤ u)
      hc.continuousOn (show h ∈ _ from ⟨by linarith, le_of_lt ht⟩))
  have hr := enough hb hx.1.2
  have hs : order β u h ^ 2 = residual β u (chemical β u h) := sq_sqrt (by linarith)
  have hm : radius u ≤ order β u h := sqrt_le_sqrt hr
  have hp := (radius_pos hu).trans_le hm
  have hd : order β u h * (2 * order β u h ^ 2 - chemical β u h) = h := by
    rw [hs]
    exact hx.2
  refine ⟨hx.1, hm, ?_, hd, pos_of_mul_pos_right (hd.trans_gt hh') hp.le⟩
  rw [hs, residual, sub_add_cancel]

theorem removal :
    Tendsto (chemical β u) (𝓝[>] 0) (𝓝 u) ∧ Tendsto (order β u) (𝓝[>] 0) (𝓝 (radius u)) := by
  have hl : Tendsto (fun h ↦ u - h / radius u) (𝓝[>] (0 : ℝ)) (𝓝 u) := by
    simpa using (tendsto_const_nhds (x := u)).sub
      ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi 0) (a := (0 : ℝ)))).div_const (radius u))
  have he : Tendsto (chemical β u) (𝓝[>] 0) (𝓝 u) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_
      ((solution hb hu).mono fun _ hh ↦ hh.1.2)
    filter_upwards [solution hb hu] with h hh
    obtain ⟨ha, hm, _, hd, hp⟩ := hh
    rw [sub_le_comm, le_div_iff₀ (radius_pos hu), mul_comm]
    refine le_trans ?_ hd.le
    exact mul_le_mul hm (by nlinarith [radius_sq hu, radius_pos hu])
      (sub_nonneg.mpr ha.2) ((radius_pos hu).le.trans hm)
  refine ⟨he, ?_⟩
  have ht := (tendsto_const_nhds (x := target β u)).sub
    ((population_continuous hb).continuousAt.tendsto.comp he)
  simpa only [target, add_sub_cancel_right] using! ht.sqrt

end
end DFT.Lattice.Bridge.BoseCloud.Cubic.Repulsive
