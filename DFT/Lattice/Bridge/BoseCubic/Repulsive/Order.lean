/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.BoseCubic.Repulsive.Finite

/-!
# Condensation at fixed density with repulsive momentum modes

## Main results

* `fixed_density` computes the amplitude and depletion for any sequence of
  finite chemical potentials satisfying the number equation in the given interval.
-/

namespace DFT.Lattice.Bridge.BoseCloud.Cubic.Repulsive

open Filter Topology Set Real
noncomputable section
open QM.ManyBody.Bose.Repulsive

variable {β u h : ℝ} (hb : 0 < β) (hu : 0 < u)

/-- Incoherent density, including fluctuations of the lowest mode. -/
def incoherentData (β h : ℝ) (j : ℕ) (μ : ℝ) :=
  totalDensity β h j μ - coherent β h j μ ^ 2

include hb hu

private lemma correction {μ ν x : ℝ} {j : ℕ} (hm : Calibrated β u h j μ)
    (hn : ν ∈ Icc (u / 2) u) (hx : x ^ 2 + population β ν = target β u) :
    (μ - ν) * (condensateMode β h j μ - x ^ 2) ≤
      2 * u * |population β ν - bath β (grid j) ν| := by
  obtain ⟨⟨hl, hr⟩, he⟩ := hm
  obtain ⟨hnl, hnr⟩ := hn
  unfold totalDensity at he
  have ha : (μ - ν) * (bath β (grid j) ν - bath β (grid j) μ) ≤ 0 := by
    rcases le_total μ ν with h' | h'
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h')
        (sub_nonneg.mpr (bath_mono hb _ h'))
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h')
        (sub_nonpos.mpr (bath_mono hb _ h'))
  have hb' : (μ - ν) * (population β ν - bath β (grid j) ν) ≤
      2 * u * |population β ν - bath β (grid j) ν| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
  rw [show condensateMode β h j μ - x ^ 2 = population β ν - bath β (grid j) μ by linarith]
  linarith

private lemma selection {ν x : ℝ} (hh : 0 < h) (hn : ν ∈ Icc (u / 2) u)
    (hx : x ^ 2 + population β ν = target β u)
    (he : x * (2 * x ^ 2 - ν) = h) (hd : 0 < 2 * x ^ 2 - ν)
    {μ : ℕ → ℝ} (hm : ∀ᶠ j in atTop, Calibrated β u h j (μ j)) :
    Tendsto (fun j ↦ coherent β h j (μ j)) atTop (𝓝 x) := by
  have hi := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp scale_limit
  have ht := ((tendsto_const_nhds (x := 2 * x ^ 2 + 2 * h * x + 8 / β)).add hi).mul hi
  have hc := ((tendsto_const_nhds (x := population β ν)).sub
    ((bath_limit hb ν).comp grid_limit)).abs.const_mul (2 * u)
  have hw := (ht.add hc).div_const (2 * x ^ 2 - ν)
  rw [mul_zero, sub_self, abs_zero, mul_zero, zero_add, zero_div] at hw
  have hs : Tendsto (fun j ↦ (coherent β h j (μ j) - x) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hw
      (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
    filter_upwards [hm, scale_limit.eventually (upper_uniform hb hh.le x)] with j hj hu'
    have hpos : 0 ≤ μ j := by linarith [hj.1.1]
    have hl := lower_at (scale j) β (μ j) ν h x he hd.le
    rw [le_div_iff₀ hd, mul_comm]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans (hl.trans
      (add_le_add (hu' _ hpos) (correction hb hu hj hn hx)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using hs.sqrt

theorem fixed_density : ∀ᶠ h in 𝓝[>] (0 : ℝ),
    (∀ᶠ j in atTop, ∃ μ, Calibrated β u h j μ) ∧
    ∀ μ : ℕ → ℝ, (∀ᶠ j in atTop, Calibrated β u h j (μ j)) →
      Tendsto (fun j ↦ coherent β h j (μ j)) atTop (𝓝 (order β u h)) ∧
      Tendsto (fun j ↦ incoherentData β h j (μ j)) atTop (𝓝 (population β (chemical β u h))) := by
  filter_upwards [solution hb hu, exists_calibration hb hu, self_mem_nhdsWithin] with h hs ha hh
  obtain ⟨hn, _, hx, he, hd⟩ := hs
  refine ⟨ha, fun μ hm ↦ ?_⟩
  have ht := selection hb hu hh hn hx he hd hm
  refine ⟨ht, ?_⟩
  have hw := (tendsto_const_nhds (x := target β u)).sub (ht.pow 2)
  rw [← hx, add_sub_cancel_left] at hw
  apply hw.congr'
  filter_upwards [hm] with j hj
  rw [incoherentData, hj.2, hx]

theorem depletion_limit :
    Tendsto (fun h ↦ population β (chemical β u h)) (𝓝[>] 0) (𝓝 (population β u)) :=
  (population_continuous hb).continuousAt.tendsto.comp (removal hb hu).1

end
end DFT.Lattice.Bridge.BoseCloud.Cubic.Repulsive
