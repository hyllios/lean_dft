/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.UniformGas.Local
import QM.ManyBody.UniformGas.Enclosure

/-! # The enclosing cube gives a lower bound for all particle numbers -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Real
open QM.ManyBody.Localization.Interface

namespace QM.ManyBody.UniformGas

open scoped Topology

variable {A B : Set X} {c : ℝ} {m : ℕ}

variable {r : ℝ} {N : ℕ}

/-- Round up the unit-density side length to cover the prescribed cube. -/
def outerSide (r c : ℝ) (N : ℕ) := ⌈r * compression c N⌉₊

lemma outer_size (r : ℝ) (hc : 0 < c) (hN : 0 < N) :
    r ≤ (outerSide r c N : ℝ) / compression c N := by
  rw [le_div_iff₀ (compression_pos hc hN)]
  exact Nat.le_ceil _

lemma outer_limit (hr : 0 < r) (hc : 0 < c) :
    Tendsto (fun n ↦ (outerSide r c n : ℝ) / compression c n) atTop (𝓝 r) := by
  have he := (tendsto_nat_ceil_div_atTop.comp
    ((compression_limit hc).const_mul_atTop hr)).mul_const r
  rw [one_mul] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  change (outerSide r c n : ℝ) / (r * compression c n) * r = _
  have := compression_pos hc hn
  field_simp

lemma outer_covers (v : X) (r : ℝ) (hc : 0 < c) (hN : 0 < N) :
    dense (flat c (cell v r)) N ≤ block v (compression c N) (outerSide r c N) := by
  have hi : cell v r ⊆ cell v ((outerSide r c N : ℝ) / compression c N) :=
    fun _ hx i ↦ ⟨(hx i).1, (hx i).2.trans (outer_size r hc hN)⟩
  rw [dense, flat_measure (cell_measurable _ _), smul_smul, block,
    compression_cube hc.le, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  intro s
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_right (Measure.restrict_mono hi le_rfl s) _

lemma outer_bound (v : X) (hr : 0 < r) (hc : 0 < c) (hN : 0 < N)
    (h : Available (dense (flat c (cell v r)) N)) :
    bulk * (((outerSide r c N : ℝ) / compression c N) ^ 3 * c ^ (4 / 3 : ℝ)) ≤
      search (dense (flat c (cell v r)) N) / (N : ℝ) ^ (4 / 3 : ℝ) := by
  let m := outerSide r c N
  have hm : 0 < m := Nat.ceil_pos.mpr (mul_pos hr (compression_pos hc hN))
  have hs := compression_pos hc hN
  have he := antitone h (block_available v m hs) (outer_covers v r hc hN)
  refine le_trans ?_ (div_le_div_of_nonneg_right he (by positivity))
  have hw : c ^ (4 / 3 : ℝ) = (c ^ (1 / 3 : ℝ)) ^ 4 := by
    rw [← four_thirds (by positivity), third hc.le]
  have hu := mul_le_mul_of_nonneg_right (bulk_le hm)
    (show 0 ≤ ((m : ℝ) / compression c N) ^ 3 * c ^ (4 / 3 : ℝ) by positivity)
  refine hu.trans_eq ?_
  rw [block_energy v m hs, ← radius_four, hw, perVolume, compression]
  have := radius_pos hN
  field_simp

lemma combine (ha : MeasurableSet A) (hb : MeasurableSet B) (hi : A ⊆ B)
    (c : ℝ) (N : ℕ) :
    dense (flat c (B \ A)) N + dense (flat c A) N = dense (flat c B) N := by
  rw [dense, dense, dense, flat_measure (hb.diff ha), flat_measure ha, flat_measure hb,
    ← smul_add, ← smul_add, ← Measure.restrict_union disjoint_sdiff_left ha,
    sdiff_union_of_subset hi]

lemma enclosure_bound (ha : MeasurableSet A) {v : X} (hr : 0 < r)
    (hi : A ⊆ cell v r) (hc : 0 < c) (hN : 0 < N)
    (h : Profile (flat c A)) (g : Profile (flat c (cell v r \ A))) :
    bulk * (((outerSide r c N : ℝ) / compression c N) ^ 3 * c ^ (4 / 3 : ℝ)) ≤
      search (dense (flat c (cell v r \ A)) N) / (N : ℝ) ^ (4 / 3 : ℝ) +
      search (dense (flat c A) N) / (N : ℝ) ^ (4 / 3 : ℝ) := by
  have hh := (g.available N).add (h.available N)
  have he := subadditive (g.available N) (h.available N)
  rw [combine ha (cell_measurable _ _) hi] at hh he
  rw [← add_div]
  exact (outer_bound v hr hc hN hh).trans (div_le_div_of_nonneg_right he (by positivity))

end QM.ManyBody.UniformGas
end
