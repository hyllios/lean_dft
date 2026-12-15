/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.BoseCubic.Repulsive.Inverse

/-!
# Removing the physical source at fixed volume

## Main results

* `small_sources` solves the number equation at fixed volume near zero.
* `reverse` shows that both the amplitude and the auxiliary source vanish
  for every allowed choice of chemical potential.
-/

namespace DFT.Lattice.Bridge.BoseCloud.Cubic.Repulsive

open Filter Topology Set Real
noncomputable section
open QM.ManyBody.Bose.Repulsive QM.Finite

variable {β u h : ℝ} (hb : 0 < β) (hu : 0 < u)

private lemma state_cont (β : ℝ) (k : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ ρ k β p.1 p.2) := by
  have hc : Continuous (fun p : ℝ × ℝ ↦ QM.ManyBody.Bose.Repulsive.energy k p.1 p.2) := by
    unfold QM.ManyBody.Bose.Repulsive.energy
    fun_prop
  exact continuous_gibbs hc (fun p ↦ hermitian k p.1 p.2) (β * (k : ℝ) ^ 2)

private lemma cont_h (β μ : ℝ) (j : ℕ) :
    Continuous (fun h ↦ totalDensity β h j μ) := by
  have ht := (state_cont β (scale j)).comp
    ((continuous_const (y := μ)).prodMk (continuous_id (X := ℝ)))
  exact (Complex.continuous_re.comp (ht.matrix_mul
    (continuous_const (y := D (scale j)))).matrix_trace).add continuous_const

include hb in
lemma symmetric_limit {μ : ℝ} (hp : 0 < μ) :
    Tendsto (fun j ↦ totalDensity β 0 j μ) atTop (𝓝 (μ / 2 + population β μ)) := by
  have hi := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have ht := ((tendsto_const_nhds
    (x := 2 * radius μ ^ 2 + 2 * 0 * radius μ + 8 / β)).add hi).mul hi
  simp only [mul_zero] at ht
  have hd : 2 * radius μ ^ 2 - μ = 0 := by rw [radius_sq hp]; ring
  have he : Tendsto (fun k ↦ (QM.ManyBody.Bose.Repulsive.density k β μ 0 - μ / 2) ^ 2)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
    filter_upwards [upper hb hp.le (le_refl 0) (radius μ)] with k hk
    have hh := lower k β μ 0 (radius μ) (by rw [hd, mul_zero]) hd.ge
    rw [hd, zero_mul, add_zero, radius_sq hp] at hh
    simp only [mul_zero] at hk
    exact hh.trans hk
  have hh : Tendsto (fun k ↦ QM.ManyBody.Bose.Repulsive.density k β μ 0) atTop (𝓝 (μ / 2)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using he.sqrt
  exact (hh.comp scale_limit).add ((bath_limit hb μ).comp grid_limit)

include hb hu in
theorem small_sources :
    ∀ᶠ j in atTop, ∀ᶠ h in 𝓝 (0 : ℝ), ∃ μ, Calibrated β u h j μ := by
  have hl : u / 2 / 2 + population β (u / 2) < target β u := by
    unfold target
    linarith [population_mono hb (show u / 2 ≤ u by linarith)]
  have hr : target β u < 2 * u / 2 + population β (2 * u) := by
    unfold target
    linarith [population_mono hb (show u ≤ 2 * u by linarith)]
  filter_upwards [(symmetric_limit hb (by positivity : 0 < u / 2)).eventually (gt_mem_nhds hl),
    (symmetric_limit hb (by positivity : 0 < 2 * u)).eventually (lt_mem_nhds hr)] with j hj hj'
  filter_upwards [(cont_h β (u / 2) j).continuousAt.tendsto.eventually (gt_mem_nhds hj),
    (cont_h β (2 * u) j).continuousAt.tendsto.eventually (lt_mem_nhds hj')] with h h1 h2
  exact intermediate_value_Icc (by linarith : u / 2 ≤ 2 * u)
    (continuous_total β h j).continuousOn (show target β u ∈ _ from ⟨le_of_lt h1, le_of_lt h2⟩)

private lemma uniform_removal {j : ℕ} {μ : ℝ → ℝ}
    (hm : ∀ᶠ h in 𝓝[>] (0 : ℝ), Calibrated β u h j (μ h)) :
    Tendsto (fun h ↦ coherent β h j (μ h)) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun p : ℝ × ℝ ↦ coherent β p.2 j p.1) :=
    Complex.continuous_re.comp ((state_cont β (scale j)).matrix_mul
      (continuous_const (y := A (scale j)))).matrix_trace
  have he := (isCompact_Icc (a := u/2) (b := 2*u)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hd, hs⟩ := Metric.uniformContinuousOn_iff.mp
    (he.uniformContinuousOn_of_continuous hc.continuousOn) ε hε
  filter_upwards [hm, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (lt_min zero_lt_one hd))] with h hh h0 hu'
  have hp : 0 < h := h0
  have hh' : h < min 1 δ := hu'
  have hl := hs (μ h, h) ⟨hh.1, hp.le, (lt_min_iff.mp hh').1.le⟩
    (μ h, 0) ⟨hh.1, le_rfl, zero_le_one⟩ (by
      simp [Prod.dist_eq, abs_of_pos hp, (lt_min_iff.mp hh').2, hd])
  simpa only [zero] using hl

include hb hu

theorem reverse {j : ℕ} {μ : ℝ → ℝ}
    (hm : ∀ᶠ h in 𝓝[>] (0 : ℝ), Calibrated β u h j (μ h)) :
    Tendsto (fun h ↦ coherent β h j (μ h)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h ↦ incoherentData β h j (μ h)) (𝓝[>] 0) (𝓝 (target β u)) ∧
    Tendsto (fun h ↦ auxiliary hb h j (μ h)) (𝓝[>] 0)
      (𝓝 (gap (box hb (grid j)).toProfile (target β u) 0, 0)) := by
  have ha := uniform_removal hm
  have hp : 0 < target β u := add_pos (half_pos hu) (population_pos hb u)
  have hd : Tendsto (fun h ↦ incoherentData β h j (μ h)) (𝓝[>] 0) (𝓝 (target β u)) := by
    have ht := (tendsto_const_nhds (x := target β u)).sub (ha.pow 2)
    rw [zero_pow (by decide : 2 ≠ 0), sub_zero] at ht
    apply ht.congr'
    filter_upwards [hm] with h hh
    rw [incoherentData, hh.2]
  let F := box hb (grid j)
  have eq {d : ℝ} (hd' : 0 < d) :
      0 < gap F.toProfile d 0 ∧ F.D (gap F.toProfile d 0) = d := by
    simpa only [total, zero_div, zero_pow (by decide : 2 ≠ 0), zero_add] using
      finite_equation F hd' le_rfl
  obtain ⟨hg, he⟩ := eq hp
  have ht : Tendsto (fun h ↦ (auxiliary hb h j (μ h)).1) (𝓝[>] 0)
      (𝓝 (gap F.toProfile (target β u) 0)) := by
    apply tendsto_order.mpr
    constructor
    · intro x hx
      by_cases h : 0 < x
      · have hh := he.symm.trans_lt (F.strict h hg hx)
        filter_upwards [hd.eventually (gt_mem_nhds hh), hd.eventually (lt_mem_nhds hp)]
          with t ht ht'
        obtain ⟨h1, h2⟩ := eq ht'
        exact (F.strict.lt_iff_gt h1 h).mp (h2.trans_lt ht)
      filter_upwards [hd.eventually (lt_mem_nhds hp)] with t ht
      exact (le_of_not_gt h).trans_lt (eq ht).1
    intro x hx
    have hh := (F.strict hg (hg.trans hx) hx).trans_eq he
    filter_upwards [hd.eventually (lt_mem_nhds hh), hd.eventually (lt_mem_nhds hp)]
      with t ht ht'
    obtain ⟨h1, h2⟩ := eq ht'
    exact (F.strict.lt_iff_gt (hg.trans hx) h1).mp (lt_of_lt_of_eq ht h2.symm)
  have hz := ht.mul ha
  rw [mul_zero] at hz
  exact ⟨ha, hd, ht.prodMk_nhds hz⟩

end
end DFT.Lattice.Bridge.BoseCloud.Cubic.Repulsive
