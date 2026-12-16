/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.UniformGas.Approximation
import QM.ManyBody.UniformGas.BlockLimit

/-! # Packing finite canonical trials under the prescribed density -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Real
open QM.ManyBody.Localization.Interface

namespace QM.ManyBody.UniformGas

open scoped Topology

variable {ρ : X → ℝ} {δ : ℝ} {z : Index}

variable {N : ℕ}

private lemma within_cell (h : Profile ρ) (hd : 0 < δ) (hz : 0 < level ρ δ z)
    (hN : 0 < N) : cut (corner δ z) δ (level ρ δ z) N ≤ (dense ρ N).restrict (grid δ z) := by
  let a := level ρ δ z
  let B := cell (corner δ z) ((side δ a N : ℝ) / compression a N)
  have he : B ⊆ grid δ z := fun _ hx i ↦ ⟨(hx i).1, (hx i).2.trans (fits hd hz hN)⟩
  have hm : MeasurableSet (grid δ z) := cell_measurable _ _
  have hb : ENNReal.ofReal a • volume.restrict (grid δ z) ≤
      (measure ρ).restrict (grid δ z) := by
    rw [measure, restrict_withDensity hm, ← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hm] with x hx
    exact ENNReal.ofReal_le_ofReal (level_le h hx)
  unfold cut block dense
  rw [compression_cube hz.le, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
    ← smul_smul, Measure.restrict_smul]
  intro s
  simp only [smul_apply, smul_eq_mul]
  have hr := Measure.restrict_mono he (le_refl (volume : Measure X)) s
  exact mul_le_mul_right (mul_le_mul_right hr _ |>.trans (hb s)) _

/-- Subadditivity for finitely many admissible intensity measures. -/
lemma finite_search {ι : Type} (F : Finset ι) (μ : ι → Measure X)
    (ha : ∀ i ∈ F, Available (μ i)) :
    Available (∑ i ∈ F, μ i) ∧ search (∑ i ∈ F, μ i) ≤ ∑ i ∈ F, search (μ i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using And.intro free_zero.available free_zero.nonpos
  | @insert i F hi ih =>
    obtain ⟨h, he⟩ := ih (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))
    have hg := ha i (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨hg.add h, (subadditive hg h).trans (add_le_add_right he _)⟩

/-- The residual measure has integer mass and may be filled at nonpositive cost. -/
theorem packed (h : Profile ρ) (hd : 0 < δ) (F : Finset Index)
    (hF : ∀ i ∈ F, 0 < level ρ δ i) (hN : 0 < N) :
    search (dense ρ N) ≤ ∑ i ∈ F, search (cut (corner δ i) δ (level ρ δ i) N) := by
  let μ (i : Index) := cut (corner δ i) δ (level ρ δ i) N
  obtain ⟨ha, he⟩ := finite_search F μ fun i hi ↦
    block_available _ _ (compression_pos (hF i hi) hN)
  refine (antitone ha (h.available N) ?_).trans he
  refine (Finset.sum_le_sum (s := F) (fun i hi ↦ within_cell h hd (hF i hi) hN)).trans ?_
  have hdj : (↑F : Set Index).Pairwise (Function.onFun Disjoint (grid δ)) :=
    fun _ _ _ _ hij ↦ grid_partition hd hij
  have hm (i : Index) : MeasurableSet (grid δ i) := cell_measurable _ _
  rw [← Finset.sum_coe_sort F, ← Measure.sum_fintype, ← Measure.restrict_biUnion_finset hdj hm]
  exact Measure.restrict_le_self

/-- Local-density upper bound in the fixed spatial coordinates. -/
theorem high_density (h : Profile ρ) {b : ℝ} (hb : bulk * (∫ x, ρ x ^ (4 / 3 : ℝ)) < b) :
    ∀ᶠ n : ℕ in atTop, search (dense ρ n) / (n : ℝ) ^ (4 / 3 : ℝ) < b := by
  obtain ⟨r, hr, F, hF, he⟩ := finite_cells h hb
  have ht := tendsto_finsetSum F (fun i hi ↦ cut_limit (corner r i) hr (hF i hi))
  filter_upwards [eventually_gt_atTop 0, ht.eventually (gt_mem_nhds he)] with n hn hu
  refine lt_of_le_of_lt ?_ hu
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (packed h hr F hF hn) (by positivity)

end QM.ManyBody.UniformGas
end
