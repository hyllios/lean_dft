/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.UniformGas.Complement

/-!
# Sharp lower bound on cubes of arbitrary admissible mass

## Main results

* `cube_lower` removes the perfect-cube restriction from the bulk lower bound.
  The only rounding is on the outside of an array of independent copies.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Real Topology
open QM.ManyBody.Localization.Interface

namespace QM.ManyBody.UniformGas

variable {v : X} {d c : ℝ} {m : ℕ}

private lemma translate_cell (v w : X) (c d : ℝ) :
    (measure (flat c (cell v d))).map (move 1 (w - v)) = measure (flat c (cell w d)) := by
  have he : move 1 (w - v) ⁻¹' cell w d = cell v d := by
    ext x
    simp only [cell, mem_preimage, move, inv_one, one_smul, mem_ofPred_eq,
      show x + (w - v) - w = x - v by abel]
  rw [flat_measure (cell_measurable _ _), flat_measure (cell_measurable _ _),
    Measure.map_smul _ (move_measurable _ _).aemeasurable, ← he,
    ← Measure.restrict_map (move_measurable _ _) (cell_measurable _ _),
    move_volume _ zero_lt_one]
  simp

private def ix (i : Fin 3 → Fin m) : Index := fun j ↦ (i j).val + 1

private lemma replicated_le (hd : 0 < d) {r : ℝ} (hr : d * m ≤ r) (c : ℝ) :
    (∑ i : Fin 3 → Fin m, measure (flat c (grid d (ix i)))) ≤
      measure (flat c (cell 0 r)) := by
  have hj : Function.Injective (ix (m := m)) := by
    intro i j h
    funext k
    exact Fin.ext (by simpa [ix] using congrFun h k)
  have hp : Pairwise (Function.onFun Disjoint (fun i : Fin 3 → Fin m ↦ grid d (ix i))) :=
    fun _ _ h ↦ grid_partition hd (hj.ne h)
  have hi : (⋃ i : Fin 3 → Fin m, grid d (ix i)) ⊆ cell 0 r := by
    intro x hx j
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    have hu := hi j
    change x j - (((ix i j : ℤ) : ℝ) - 1) * d ∈ Ioc 0 d at hu
    simp [ix] at hu
    have hn : (↑(i j).val : ℝ) + 1 ≤ m := by exact_mod_cast (i j).isLt
    have hl := mul_le_mul_of_nonneg_right hn hd.le
    rw [sub_zero]
    constructor
    · nlinarith [show 0 ≤ (↑(i j).val : ℝ) * d by positivity]
    · linarith
  have hm (i : Fin 3 → Fin m) : MeasurableSet (grid d (ix i)) := cell_measurable _ _
  simp only [flat_measure (cell_measurable 0 r), flat_measure (hm _), ← Finset.smul_sum,
    ← Measure.sum_fintype, ← Measure.restrict_iUnion hp hm]
  intro s
  simp only [smul_apply, smul_eq_mul]
  exact mul_le_mul_right (Measure.restrict_mono hi le_rfl s) _

/-- Fill any unused space at nonpositive cost. -/
private lemma replicated (h : Available (measure (flat c (cell v d)))) (hd : 0 < d)
    {r : ℝ} (hr : d * m ≤ r) (ha : Available (measure (flat c (cell 0 r)))) :
    search (measure (flat c (cell 0 r))) ≤
      (m : ℝ) ^ 3 * search (measure (flat c (cell v d))) := by
  have ht (w : X) : Available (measure (flat c (cell w d))) ∧
      search (measure (flat c (cell w d))) = search (measure (flat c (cell v d))) := by
    have hu := h.push (w - v) zero_lt_one
    have he := similarity (w - v) h zero_lt_one
    rw [translate_cell] at hu he
    exact ⟨hu, by simpa using he⟩
  let μ (i : Fin 3 → Fin m) := measure (flat c (grid d (ix i)))
  obtain ⟨hg, he⟩ := finite_search Finset.univ μ fun _ _ ↦ (ht _).1
  refine (antitone hg ha (replicated_le hd hr c)).trans (he.trans_eq ?_)
  have eq (i : Fin 3 → Fin m) : search (μ i) = search (measure (flat c (cell v d))) := (ht _).2
  simp [eq]

private lemma scaled_lower (h : Available (measure (flat c (cell v d)))) (hd : 0 < d)
    {s : ℝ} (hs : 0 < s) (hc : s ^ 3 = c) (hm : 0 < m) :
    bulk * (((⌈d * s * m⌉₊ : ℝ) / (d * s * m) * d) ^ 3 * c ^ (4 / 3 : ℝ)) ≤
      search (measure (flat c (cell v d))) := by
  let k := ⌈d * s * m⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have he : block 0 s k = measure (flat c (cell 0 (k / s))) := by
    rw [flat_measure (cell_measurable _ _), block, hc]
  have hr : d * m ≤ k / s := by
    rw [le_div_iff₀ hs, mul_right_comm]
    exact Nat.le_ceil _
  have hu := replicated h hd hr (he ▸ block_available 0 k hs)
  rw [← he, block_energy 0 k hs] at hu
  have hl := mul_le_mul_of_nonneg_left ((le_div_iff₀
    (by positivity : 0 < (k : ℝ) ^ 3)).mp (bulk_le hk)) hs.le
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (m : ℝ) ^ 3)
  refine le_trans (le_of_eq ?_) (hl.trans hu)
  rw [← hc, four_thirds hs.le]
  unfold k
  field_simp

/-- The sharp bulk lower bound holds for every admissible cube at any positive density. -/
theorem cube_lower (h : Available (measure (flat c (cell v d)))) (hd : 0 < d) (hc : 0 < c) :
    bulk * (d ^ 3 * c ^ (4 / 3 : ℝ)) ≤ search (measure (flat c (cell v d))) := by
  let s := c ^ (1 / 3 : ℝ)
  have hs : 0 < s := Real.rpow_pos_of_pos hc _
  have ht := (tendsto_nat_ceil_div_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos hd hs))).mul_const d
  rw [one_mul] at ht
  apply le_of_tendsto (((ht.pow 3).mul_const (c ^ (4 / 3 : ℝ))).const_mul bulk)
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact scaled_lower h hd hs (third hc.le) hm

end QM.ManyBody.UniformGas
end
