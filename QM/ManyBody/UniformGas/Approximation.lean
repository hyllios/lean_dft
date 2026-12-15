/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.UniformGas.Grid
import QM.ManyBody.UniformGas.Profile

/-! # Approximation of the local energy by finite lower sums -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Real
open QM.ManyBody.Localization.Interface

namespace QM.ManyBody.UniformGas

open scoped Topology

variable {ρ : X → ℝ} {δ : ℝ} {z : Index}

/-- Infimum of the target density on a cell. -/
def level (ρ : X → ℝ) (δ : ℝ) (z : Index) := sInf (ρ '' grid δ z)

/-- The local integrand sampled from below. -/
def lowerStep (ρ : X → ℝ) (δ : ℝ) (x : X) :=
  level ρ δ (locate δ x) ^ (4 / 3 : ℝ)

lemma level_nonneg (h : Profile ρ) (δ : ℝ) (z : Index) : 0 ≤ level ρ δ z :=
  Real.sInf_nonneg (forall_mem_image.mpr fun x _ ↦ h.nonneg x)

lemma level_le (h : Profile ρ) {x : X} (hx : x ∈ grid δ z) : level ρ δ z ≤ ρ x :=
  csInf_le ⟨0, forall_mem_image.mpr fun y _ ↦ h.nonneg y⟩ (mem_image_of_mem _ hx)

lemma level_limit (h : Profile ρ) {x : X} (hx : LowerSemicontinuousAt ρ x) :
    Tendsto (fun r ↦ level ρ r (locate r x)) (𝓝[>] 0) (𝓝 (ρ x)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨b, hab, hb⟩ := exists_between ha
    obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp
      (lowerSemicontinuousAt_iff.mp hx b hb)
    filter_upwards [eventually_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (half_pos hε))] with r hr hs
    have hm : x ∈ grid r (locate r x) := (mem_grid hr).mpr rfl
    refine hab.trans_le <| le_csInf ⟨_, mem_image_of_mem ρ hm⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (he ((grid_size hr hm hy).trans_lt (by linarith))).le
  · intro b hb
    filter_upwards [eventually_mem_nhdsWithin] with r hr
    exact (level_le h ((mem_grid hr).mpr rfl)).trans_lt hb

lemma lowerStep_measurable (ρ : X → ℝ) (hd : 0 < δ) : Measurable (lowerStep ρ δ) :=
  (measurable_of_countable (fun z ↦ level ρ δ z ^ (4 / 3 : ℝ))).comp (locate_measurable hd)

lemma lowerStep_le (h : Profile ρ) (hd : 0 < δ) (x : X) :
    ‖lowerStep ρ δ x‖ ≤ ρ x ^ (4 / 3 : ℝ) := by
  rw [lowerStep, Real.norm_of_nonneg (Real.rpow_nonneg (level_nonneg h _ _) _)]
  exact Real.rpow_le_rpow (level_nonneg h _ _) (level_le h ((mem_grid hd).mpr rfl))
    (by norm_num)

lemma lowerStep_limit (h : Profile ρ) :
    Tendsto (fun r ↦ ∫ x, lowerStep ρ r x) (𝓝[>] 0) (𝓝 (∫ x, ρ x ^ (4 / 3 : ℝ))) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ρ x ^ (4 / 3 : ℝ))
    ?_ ?_ h.power ?_
  · filter_upwards [eventually_mem_nhdsWithin] with r hr
    exact (lowerStep_measurable ρ hr).aestronglyMeasurable
  · filter_upwards [eventually_mem_nhdsWithin] with r hr
    exact ae_of_all _ (lowerStep_le h hr)
  · filter_upwards [h.regular] with x hx
    exact (level_limit h hx).rpow_const (Or.inr (by norm_num))

lemma lowerStep_sum (h : Profile ρ) (hd : 0 < δ) :
    HasSum (fun i ↦ δ ^ 3 * level ρ δ i ^ (4 / 3 : ℝ)) (∫ x, lowerStep ρ δ x) := by
  have hi : Integrable (lowerStep ρ δ) := h.power.mono'
    (lowerStep_measurable ρ hd).aestronglyMeasurable (ae_of_all _ (lowerStep_le h hd))
  have hs := hasSum_integral_iUnion (s := grid δ) (fun i ↦ cell_measurable (corner δ i) δ)
    (grid_partition hd) hi.integrableOn
  have he (i : Index) : (∫ x in grid δ i, lowerStep ρ δ x) =
      δ ^ 3 * level ρ δ i ^ (4 / 3 : ℝ) := by
    have hc : EqOn (lowerStep ρ δ) (fun _ ↦ level ρ δ i ^ (4 / 3 : ℝ)) (grid δ i) := by
      intro x hx
      rw [lowerStep, (mem_grid hd).mp hx]
    rw [setIntegral_congr_fun (s := grid δ i) (cell_measurable _ _) hc, setIntegral_const,
      smul_eq_mul,
      Measure.real, grid, cell_volume _ hd.le, ENNReal.toReal_ofReal (by positivity)]
  simpa only [he, grid_covers hd, Measure.restrict_univ] using hs

/-- Finite cell sums suffice even on unbounded support. -/
theorem finite_cells (h : Profile ρ) {b : ℝ}
    (hb : bulk * (∫ x, ρ x ^ (4 / 3 : ℝ)) < b) :
    ∃ r : ℝ, 0 < r ∧ ∃ F : Finset Index,
      (∀ i ∈ F, 0 < level ρ r i) ∧
      ∑ i ∈ F, bulk * (r ^ 3 * level ρ r i ^ (4 / 3 : ℝ)) < b := by
  classical
  obtain ⟨r, hr, he⟩ := (eventually_mem_nhdsWithin.and
    (((lowerStep_limit h).const_mul bulk).eventually (gt_mem_nhds hb))).exists
  have ht := (lowerStep_sum h hr).mul_left bulk
  obtain ⟨F, hF⟩ := (ht.eventually (gt_mem_nhds he)).exists
  refine ⟨r, hr, F.filter (fun i ↦ 0 < level ρ r i), fun i hi ↦
    (Finset.mem_filter.mp hi).2, ?_⟩
  rw [Finset.sum_filter_of_ne]
  · exact hF
  · intro i _ hi
    by_contra hn
    have hz := le_antisymm (not_lt.mp hn) (level_nonneg h r i)
    simp [hz, Real.zero_rpow (by norm_num : (4 / 3 : ℝ) ≠ 0)] at hi

end QM.ManyBody.UniformGas
end
