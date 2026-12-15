/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.General.Recovery.Existence
import ForMathlib.Analysis.Sobolev.Glaeser

/-! # Strong-coupling recovery for smooth two-electron densities

## Main results

* `smooth` identifies both limits for normalized compactly supported C² densities
  in every positive dimension and produces a sequence with sublinear kinetic cost.
-/

open MeasureTheory QM.ManyBody.CoordinateScaling
open Set Filter Finset
open scoped Topology

namespace DFT.Continuum.General.Scaling.Recovery
noncomputable section

variable {d : ℕ} {ρ φ : Site d → ℝ}

/-- An approximate minimum at each integer coupling suffices for both limits. -/
theorem sequence [Nonempty (Two ρ)] (hl :
    Tendsto (fun l ↦ functional 1 (PairKernel.coulomb d) ρ l / l)
      atTop (𝓝 (transport ρ))) :
    ∃ u : ℕ → Two ρ,
      Tendsto (fun n ↦ (u n).val.interaction (PairKernel.coulomb d)) atTop (𝓝 (transport ρ)) ∧
      Tendsto (fun n ↦ (u n).val.kinetic / (n : ℝ)) atTop (𝓝 0) := by
  let F := functional 1 (PairKernel.coulomb d) ρ
  have ht (n : ℕ) : ∃ u : Two ρ, cost 1 (PairKernel.coulomb d) ρ n u < F n + 1 :=
    exists_lt_of_ciInf_lt (show F n < F n + 1 by linarith)
  choose u hu using ht
  let W := fun n ↦ (u n).val.interaction (PairKernel.coulomb d)
  let T := fun n ↦ (u n).val.kinetic / (n : ℝ)
  let G := fun n : ℕ ↦ F n / n + 1 / (n : ℝ)
  have hg : Tendsto G atTop (𝓝 (transport ρ)) := by
    simpa only [add_zero, G, F, Function.comp_def] using
      ((hl.comp tendsto_natCast_atTop_atTop).add
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)))
  have hb : ∀ᶠ n in atTop, T n + W n ≤ G n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : (0 : ℝ) < n := by exact_mod_cast hn
    have h := div_le_div_of_nonneg_right (hu n).le hp.le
    rw [cost, add_div, mul_div_cancel_left₀ _ hp.ne', add_div] at h
    exact h
  have hn (n) : 0 ≤ T n := by unfold T FormState.kinetic; positivity
  have hw (n) : transport ρ ≤ W n := transport_le_trial (u n)
  refine ⟨u, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall hw) (hb.mono fun n h ↦ le_trans (le_add_of_nonneg_left (hn n)) h), ?_⟩
  have he : Tendsto (fun n ↦ G n - transport ρ) atTop (𝓝 0) := by
    simpa only [sub_self] using hg.sub_const (transport ρ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall hn) (hb.mono fun n h ↦ by
      change T n ≤ G n - transport ρ
      linarith [hw n])

/-- Exact recovery without radial symmetry or an assumed finite-cost plan. -/
theorem smooth (hd : 0 < d) (hs : ContDiff ℝ 2 ρ) (hk : HasCompactSupport ρ)
    (hn : ∀ x, 0 ≤ ρ x) (hm : ∫ x, ρ x = 2) :
    interactionInf ρ = transport ρ ∧
    Tendsto (fun l ↦ functional 1 (PairKernel.coulomb d) ρ l / l)
      atTop (𝓝 (transport ρ)) ∧
    Tendsto (fun γ ↦ functional 1 (PairKernel.coulomb d) (scaleDensity γ ρ) 1 / γ)
      (𝓝[>] 0) (𝓝 (transport ρ)) ∧
    ∃ u : ℕ → Two ρ,
      Tendsto (fun n ↦ (u n).val.interaction (PairKernel.coulomb d)) atTop (𝓝 (transport ρ)) ∧
      Tendsto (fun n ↦ (u n).val.kinetic / (n : ℝ)) atTop (𝓝 0) := by
  let f (x : Site d) := ρ x / 2
  let φ (x : Site d) := √(f x)
  have hf : ContDiff ℝ 2 f := by unfold f; fun_prop
  have hn' (x) : 0 ≤ f x := div_nonneg (hn x) (by norm_num)
  have hf' : HasCompactSupport f := hk.mono' fun x hx ↦
    subset_tsupport ρ (show ρ x ≠ 0 from fun e ↦ hx (by simp [f, e]))
  have hk' : HasCompactSupport φ := hf'.mono' fun x hx ↦
    subset_tsupport f (show f x ≠ 0 from fun e ↦ hx (by simp [φ, e]))
  obtain ⟨K, hK⟩ := hf.exists_lipschitzWith_sqrt hf' hn'
  have hl : LocallyLipschitz φ := hK.locallyLipschitz
  have hρ (x) : ρ x = 2 * φ x ^ 2 := by
    rw [show φ x ^ 2 = f x from Real.sq_sqrt (hn' x)]
    unfold f
    ring
  have hi : ∫ x, φ x ^ 2 = 1 := by
    simp only [φ, Real.sq_sqrt (hn' _)]
    rw [show f = (fun x ↦ ρ x / 2) from rfl, integral_div, hm]
    norm_num
  obtain ⟨hq, hp⟩ := admissible hd hl hk' hρ hi
  obtain ⟨he, ht, hg⟩ := limits hl hk' hρ
  exact ⟨he, ht, hg, sequence ht⟩


end
end DFT.Continuum.General.Scaling.Recovery
