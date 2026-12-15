/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.UniformGas.Dilation

/-! # Exact integer particle counts inside a macroscopic cell -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Real
open QM.ManyBody.Localization.Interface

namespace QM.ManyBody.UniformGas

open scoped Topology

/-- Linear expansion associated with the mass multiplier N. -/
def radius (N : ℕ) := (N : ℝ) ^ (1 / 3 : ℝ)

/-- The compression producing density N times a. -/
def compression (a : ℝ) (N : ℕ) := radius N * a ^ (1 / 3 : ℝ)

/-- Largest integer side length at unit density fitting the cell after compression. -/
def side (δ a : ℝ) (N : ℕ) := ⌊δ * compression a N⌋₊

def cut (v : X) (δ a : ℝ) (N : ℕ) := block v (compression a N) (side δ a N)

variable {a δ : ℝ} {N : ℕ}

lemma radius_pos (hN : 0 < N) : 0 < radius N := by unfold radius; positivity

lemma third (ha : 0 ≤ a) : (a ^ (1 / 3 : ℝ)) ^ 3 = a := by
  rw [← Real.rpow_mul_natCast ha, show (1 / 3 : ℝ) * ↑(3 : ℕ) = 1 by norm_num,
    Real.rpow_one]

lemma radius_cube (N : ℕ) : radius N ^ 3 = N := third (by positivity)

lemma radius_four (N : ℕ) : radius N ^ 4 = (N : ℝ) ^ (4 / 3 : ℝ) := by
  rw [← four_thirds (show 0 ≤ radius N by unfold radius; positivity), radius_cube]

lemma compression_pos (ha : 0 < a) (hN : 0 < N) : 0 < compression a N :=
  mul_pos (radius_pos hN) (Real.rpow_pos_of_pos ha _)

lemma compression_cube (ha : 0 ≤ a) (N : ℕ) : compression a N ^ 3 = N * a := by
  rw [compression, mul_pow, radius_cube, third ha]

lemma compression_limit (ha : 0 < a) : Tendsto (compression a) atTop atTop :=
  ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
    tendsto_natCast_atTop_atTop).atTop_mul_const (Real.rpow_pos_of_pos ha _)

lemma side_limit (hd : 0 < δ) (ha : 0 < a) : Tendsto (side δ a) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((compression_limit ha).const_mul_atTop hd)

lemma fits (hd : 0 < δ) (ha : 0 < a) (hN : 0 < N) :
    (side δ a N : ℝ) / compression a N ≤ δ := by
  rw [div_le_iff₀ (compression_pos ha hN)]
  exact Nat.floor_le (mul_pos hd (compression_pos ha hN)).le

lemma filled (hd : 0 < δ) (ha : 0 < a) :
    Tendsto (fun n ↦ (side δ a n : ℝ) / compression a n) atTop (𝓝 δ) := by
  have he := (tendsto_nat_floor_div_atTop.comp
    ((compression_limit ha).const_mul_atTop hd)).mul_const δ
  rw [one_mul] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  change (side δ a n : ℝ) / (δ * compression a n) * δ = _
  have := compression_pos ha hn
  field_simp

lemma cut_identity (v : X) (ha : 0 < a) (hN : 0 < N) (hm : 0 < side δ a N) :
    search (cut v δ a N) / (N : ℝ) ^ (4 / 3 : ℝ) =
      perVolume (side δ a N) *
        (((side δ a N : ℝ) / compression a N) ^ 3 * a ^ (4 / 3 : ℝ)) := by
  have he : a ^ (4 / 3 : ℝ) = (a ^ (1 / 3 : ℝ)) ^ 4 := by
    rw [← four_thirds (by positivity), third ha.le]
  have hr := radius_pos hN
  rw [cut, block_energy _ _ (compression_pos ha hN), ← radius_four, he,
    perVolume, compression]
  field_simp

lemma cut_limit (v : X) (hd : 0 < δ) (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ search (cut v δ a n) / (n : ℝ) ^ (4 / 3 : ℝ))
      atTop (𝓝 (bulk * (δ ^ 3 * a ^ (4 / 3 : ℝ)))) := by
  have ht := side_limit hd ha
  have he := (thermodynamic.2.2.comp ht).mul (((filled hd ha).pow 3).mul_const
    (a ^ (4 / 3 : ℝ)))
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0, ht.eventually (eventually_gt_atTop 0)] with n hn hm
  exact (cut_identity v ha hn hm).symm

end QM.ManyBody.UniformGas
end
