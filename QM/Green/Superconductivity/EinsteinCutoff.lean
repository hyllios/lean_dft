/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Thermal displacement poles with a finite oscillator cutoff

## Main results

* `edge` identifies the boundary term in the truncated Lehmann weight.
* `attenuation_bounds` and `attenuation_limit` control removal of the cutoff.
-/

namespace QM.Green.Migdal
open Filter Topology
noncomputable section

def partition (r : ℝ) (L : ℕ) := ∑ j ∈ Finset.range (L + 1), Real.exp (-r) ^ j

/-- Adjacent number states have squared displacement matrix element `j+1`. -/
def strength (r : ℝ) (L : ℕ) :=
  ∑ j ∈ Finset.range L, ((j : ℝ) + 1) * (Real.exp (-r) ^ j - Real.exp (-r) ^ (j + 1))

def attenuation (r : ℝ) (L : ℕ) := strength r L / partition r L

private lemma partition_ge (r : ℝ) (L : ℕ) : 1 ≤ partition r L := by
  have he := Finset.single_le_sum (f := fun j => Real.exp (-r) ^ j)
    (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.succ_pos L))
  simpa [partition] using he

theorem edge (r : ℝ) (L : ℕ) :
    attenuation r L = 1 - ((L : ℝ) + 1) * Real.exp (-r) ^ L / partition r L := by
  have he : strength r L = partition r L - ((L : ℝ) + 1) * Real.exp (-r) ^ L := by
    induction L with
    | zero => simp [strength, partition]
    | succ L ih =>
      unfold strength partition at *
      rw [Finset.sum_range_succ _ L, Finset.sum_range_succ _ (L+1), ih, Nat.cast_succ]
      ring
  rw [attenuation, he, sub_div, div_self (zero_lt_one.trans_le (partition_ge r L)).ne']

variable {r : ℝ}

theorem attenuation_bounds (hr : 0 < r) (L : ℕ) :
    0 ≤ attenuation r L ∧ attenuation r L ≤ 1 := by
  have hp := zero_lt_one.trans_le (partition_ge r L)
  constructor
  · apply div_nonneg _ hp.le
    apply Finset.sum_nonneg
    intro j _
    apply mul_nonneg (by positivity)
    rw [pow_succ]
    exact sub_nonneg.mpr (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by linarith)))
  rw [edge]
  exact sub_le_self _ (by positivity)

theorem attenuation_limit (hr : 0 < r) : Tendsto (attenuation r) atTop (𝓝 1) := by
  have hq := (Real.exp_pos (-r)).le
  have hq' := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr)
  have he := (tendsto_self_mul_const_pow_of_lt_one hq hq').add
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq')
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub he
  rw [add_zero, sub_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds ?_
    (fun L => (attenuation_bounds hr L).2)
  intro L
  rw [edge]
  apply sub_le_sub le_rfl
  rw [add_mul, one_mul]
  exact div_le_self (by positivity) (partition_ge r L)

end
end QM.Green.Migdal
