/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.UniformGas.Tiling

/-! # The classical uniform gas limit in expanding cubes -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Real
open QM.ManyBody.Localization.Interface

namespace QM.ManyBody.UniformGas

open scoped Topology

/-- Finite-volume energy per particle at unit density. -/
def perVolume (n : ℕ) := energy (cube n) / (n : ℝ) ^ 3

/-- The canonical classical uniform gas constant. -/
def bulk := sInf (perVolume '' Set.Ioi 0)

lemma admissible (n : ℕ) : Nonempty (Law (cube n)) := by
  obtain ⟨L, _⟩ := free_box (fun _ ↦ n)
  exact ⟨L⟩

private lemma candidates : (perVolume '' Set.Ioi 0).Nonempty :=
  ⟨_, mem_image_of_mem _ (show (1 : ℕ) ∈ Set.Ioi 0 from Nat.one_pos)⟩

private lemma bounded : -(9 / 2) ∈ lowerBounds (perVolume '' Set.Ioi 0) := by
  rintro _ ⟨n, hn, rfl⟩
  change 0 < n at hn
  obtain ⟨L⟩ := admissible n
  unfold perVolume
  apply (le_div_iff₀ (by positivity : 0 < (n : ℝ) ^ 3)).mpr
  simpa [Measure.real, volume_cube] using lower_energy L

lemma bulk_le {n : ℕ} (hn : 0 < n) : bulk ≤ perVolume n :=
  csInf_le ⟨_, bounded⟩ (mem_image_of_mem _ hn)

lemma bounds : -(9 / 2) ≤ bulk ∧ bulk < 0 := by
  refine ⟨le_csInf candidates bounded, lt_of_le_of_lt (bulk_le Nat.one_pos) ?_⟩
  obtain ⟨L, h⟩ := unit_negative
  simpa [perVolume] using L.upper.trans_lt h

lemma near_bulk {b : ℝ} (hb : bulk < b) :
    ∃ k : ℕ, 0 < k ∧ ∃ L : Law (cube k), L.energy / (k : ℝ) ^ 3 < b := by
  obtain ⟨_, ⟨k, hk, rfl⟩, he⟩ := exists_lt_of_csInf_lt candidates hb
  change 0 < k at hk
  obtain ⟨L⟩ := admissible k
  have hp : 0 < (k : ℝ) ^ 3 := by positivity
  obtain ⟨_, ⟨K, rfl⟩, hK⟩ := exists_lt_of_csInf_lt
    (show (range (@Law.energy (cube k))).Nonempty from ⟨_, mem_range_self L⟩)
    ((div_lt_iff₀ hp).mp he)
  exact ⟨k, hk, K, (div_lt_iff₀ hp).mpr hK⟩

private lemma fraction {k : ℕ} (hk : 0 < k) :
    Tendsto (fun n : ℕ ↦ (↑(n / k : ℕ) : ℝ) / n) atTop (𝓝 (1 / (k : ℝ))) := by
  have he : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl := (tendsto_const_nhds (x := 1 / (k : ℝ))).sub he
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hu : (n : ℝ) < k * ((↑(n / k : ℕ) : ℝ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ n hk
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast Nat.div_mul_le_self n k

/-- The thermodynamic limit equals the infimum over all positive integer side lengths. -/
theorem thermodynamic :
    -(9 / 2) ≤ bulk ∧ bulk < 0 ∧ Tendsto perVolume atTop (𝓝 bulk) := by
  refine ⟨bounds.1, bounds.2, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro a ha
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact ha.trans_le (bulk_le hn)
  · intro b hb
    obtain ⟨k, hk, L, hL⟩ := near_bulk hb
    have he := ((fraction hk).pow 3).mul_const L.energy
    rw [div_pow, one_pow, one_div, inv_mul_eq_div] at he
    filter_upwards [he.eventually (gt_mem_nhds hL)] with n hn
    refine lt_of_le_of_lt ?_ hn
    simp only [perVolume, div_pow, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (tile n k L) (by positivity)

end QM.ManyBody.UniformGas
end
