/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.UniformGas.Majorant

/-!
# Upper grid profiles with commensurate masses

## Main results

* `array_majorant` approximates the local expression from the lower-energy
  side using a multiple of an array with integer cell masses.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Real Topology
open QM.ManyBody.Localization.Interface

namespace QM.ManyBody.UniformGas

variable {ρ : X → ℝ} {d : ℝ} {x : X}

private def counts (ρ : X → ℝ) (d : ℝ) (i : Index) := ⌈peak ρ d i / d⌉₊

private def rounded (ρ : X → ℝ) (d : ℝ) (x : X) := d * counts ρ d (locate d x)

private lemma rounded_bounds (h : Profile ρ) (hd : 0 < d) (x : X) :
    ρ x ≤ rounded ρ d x ∧ rounded ρ d x ≤ peak ρ d (locate d x) + d := by
  let a := peak ρ d (locate d x)
  have hn : 0 ≤ a := peak_nonneg h _ _
  have hl := mul_le_mul_of_nonneg_left (Nat.le_ceil (a / d)) hd.le
  have hu := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (div_nonneg hn hd.le)).le hd.le
  rw [mul_div_cancel₀ _ hd.ne'] at hl
  rw [mul_add, mul_div_cancel₀ _ hd.ne', mul_one] at hu
  exact ⟨(le_peak h ((mem_grid hd).mpr rfl)).trans hl, hu⟩

private lemma rounded_measurable (ρ : X → ℝ) (hd : 0 < d) : Measurable (rounded ρ d) :=
  (measurable_of_countable (fun i ↦ d * (counts ρ d i : ℝ))).comp (locate_measurable hd)

private lemma rounded_limit (h : Profile ρ) (hs : Bornology.IsBounded (Function.support ρ))
    (ht : ∀ᵐ x, ContinuousAt ρ x) :
    Tendsto (fun r ↦ ∫ x, rounded ρ r x ^ (4 / 3 : ℝ)) (𝓝[>] 0)
      (𝓝 (∫ x, ρ x ^ (4 / 3 : ℝ))) := by
  obtain ⟨M, hp, hb⟩ := h.bounded
  obtain ⟨R, hR⟩ := hs.subset_closedBall 0
  let A := Metric.closedBall (0 : X) (R + 2)
  have hi : Integrable (A.indicator (fun _ ↦ (M + 1) ^ (4 / 3 : ℝ))) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (measure_closedBall_lt_top.ne))
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
  · filter_upwards [eventually_mem_nhdsWithin] with r hr
    exact ((rounded_measurable ρ hr).pow_const _).aestronglyMeasurable
  · filter_upwards [eventually_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds zero_lt_one)] with r hr hu
    apply ae_of_all
    intro x
    have hm : x ∈ grid r (locate r x) := (mem_grid hr).mpr rfl
    obtain ⟨hl, hh⟩ := rounded_bounds h hr x
    have hn := (h.nonneg x).trans hl
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hn _)]
    by_cases hz : 0 < peak ρ r (locate r x)
    · obtain ⟨y, hy, hpos⟩ := peak_witness hz
      have ha : x ∈ A := by
        have hdist := Metric.mem_closedBall.mp (hR (show y ∈ Function.support ρ from hpos.ne'))
        exact Metric.mem_closedBall.mpr ((dist_triangle x y 0).trans
          (by linarith [grid_size hr hy hm]))
      rw [indicator_of_mem ha]
      exact Real.rpow_le_rpow hn (hh.trans (add_le_add (peak_le hm fun y _ ↦ hb y) hu.le))
        (by norm_num)
    · have hzero := Nat.ceil_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg (not_lt.mp hz)
        (show 0 ≤ r from le_of_lt hr))
      rw [rounded, counts, hzero, Nat.cast_zero, mul_zero, Real.zero_rpow (by norm_num)]
      exact indicator_nonneg (fun _ _ ↦ by positivity) _
  · filter_upwards [ht] with x hx
    have hu := (peak_limit h hx).add (tendsto_id.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
    rw [add_zero] at hu
    have he : Tendsto (fun r ↦ rounded ρ r x) (𝓝[>] 0) (𝓝 (ρ x)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
        (eventually_mem_nhdsWithin.mono fun _ hr ↦ (rounded_bounds h hr x).1)
        (eventually_mem_nhdsWithin.mono fun _ hr ↦ (rounded_bounds h hr x).2)
    exact he.rpow_const (Or.inr (by norm_num))

/-- The factor d⁴ turns an integer population per cell of volume d³ into a
density rounded upwards to the next multiple of d. -/
theorem array_majorant (h : Profile ρ) (hs : Bornology.IsBounded (Function.support ρ))
    (ht : ∀ᵐ x, ContinuousAt ρ x) {a : ℝ}
    (ha : a < bulk * (∫ x, ρ x ^ (4 / 3 : ℝ))) :
    ∃ (d : ℝ) (F : Finset Index) (m : Index → ℕ), 0 < d ∧ (∀ i ∈ F, 0 < m i) ∧
      (∀ x, ρ x ≤ d ^ 4 * arrayDensity d F m x) ∧
      a < bulk * (∫ x, (d ^ 4 * arrayDensity d F m x) ^ (4 / 3 : ℝ)) := by
  classical
  obtain ⟨r, hr, he⟩ := (eventually_mem_nhdsWithin.and
    (((rounded_limit h hs ht).const_mul bulk).eventually (lt_mem_nhds ha))).exists
  change 0 < r at hr
  let F := (active_finite hs hr).toFinset
  have eq (x : X) : r ^ 4 * arrayDensity r F (counts ρ r) x = rounded ρ r x := by
    rw [array_value hr]
    by_cases hx : 0 < peak ρ r (locate r x)
    · rw [ite_eq_left (show locate r x ∈ F by simpa [F] using hx), rounded]
      field_simp
    · have hz := Nat.ceil_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg (not_lt.mp hx) hr.le)
      simp [rounded, counts, hz]
  refine ⟨r, F, counts ρ r, hr, fun i hi ↦ Nat.ceil_pos.mpr
    (div_pos (show 0 < peak ρ r i by simpa [F] using hi) hr), fun x ↦ ?_, ?_⟩
  · rw [eq]
    exact (rounded_bounds h hr x).1
  · simp_rw [eq]
    exact he

end QM.ManyBody.UniformGas
end
