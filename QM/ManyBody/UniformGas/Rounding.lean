/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.UniformGas.BlockLimit

/-! # Tiling estimates with a fixed reference cube -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Real
open QM.ManyBody.Localization.Interface

namespace QM.ManyBody.UniformGas

open scoped Topology

variable {a δ : ℝ} {k N : ℕ}

lemma perVolume_nonpos (k : ℕ) : perVolume k ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (free_box _).upper (by positivity)

lemma optimal_tile (m k : ℕ) :
    energy (cube m) ≤ (↑(m / k : ℕ) : ℝ) ^ 3 * energy (cube k) := by
  by_cases hz : m / k = 0
  · rw [hz, Nat.cast_zero, zero_pow (by decide : 3 ≠ 0), zero_mul]
    exact (free_box _).upper
  have hp : 0 < (↑(m / k : ℕ) : ℝ) ^ 3 := by positivity
  rw [mul_comm, ← div_le_iff₀ hp]
  obtain ⟨L⟩ := admissible k
  apply le_csInf ⟨_, mem_range_self L⟩
  rintro _ ⟨K, rfl⟩
  rw [div_le_iff₀ hp, mul_comm]
  exact tile m k K

/-- Occupied width in units of d times the sample length scale. -/
def occupied (δ a : ℝ) (N k : ℕ) :=
  (↑(side δ a N / k * k : ℕ) : ℝ) / (δ * radius N)

lemma occupied_bounds (hd : 0 < δ) (ha : 0 ≤ a) (hN : 0 < N) (hk : 0 < k) :
    0 ≤ occupied δ a N k ∧ occupied δ a N k ≤ a ^ (1 / 3 : ℝ) ∧
    a ^ (1 / 3 : ℝ) - occupied δ a N k ≤ k / (δ * radius N) := by
  have hr := radius_pos hN
  have hp : 0 < δ * radius N := by positivity
  have hn : 0 ≤ δ * compression a N := by unfold compression; positivity
  unfold occupied
  refine ⟨by positivity, (div_le_iff₀ hp).mpr ?_, ?_⟩
  · have he : (↑(side δ a N / k * k : ℕ) : ℝ) ≤ side δ a N := by
      exact_mod_cast Nat.div_mul_le_self (side δ a N) k
    exact (he.trans (Nat.floor_le hn)).trans_eq (by unfold compression; ring)
  · have he := (Nat.floor_lt hn).mp (Nat.lt_mul_div_succ (side δ a N) hk)
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hp]
    unfold compression at he
    push_cast at he ⊢
    linarith

lemma cut_upper (v : X) (hd : 0 < δ) (ha : 0 < a) (hN : 0 < N) (hk : 0 < k) :
    search (cut v δ a N) / (N : ℝ) ^ (4 / 3 : ℝ) ≤
      δ ^ 3 * (perVolume k * (occupied δ a N k ^ 3 * a ^ (1 / 3 : ℝ))) := by
  rw [cut, block_energy _ _ (compression_pos ha hN), ← radius_four]
  have hr := radius_pos hN
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (optimal_tile _ k) (compression_pos ha hN).le) (by positivity : 0 ≤ radius N ^ 4)).trans_eq ?_
  unfold perVolume occupied compression
  rw [Nat.cast_mul]
  field_simp

end QM.ManyBody.UniformGas
end
