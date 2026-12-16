/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.UniformGas.Completion

/-!
# Finite grids with integer mean cell populations

## Main results

* `array_profile` verifies canonical representability and regularity.
* `array_power` computes the local expression exactly.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Real Topology
open QM.ManyBody.Localization.Interface

namespace QM.ManyBody.UniformGas

/-- A single cell with the given mean particle count. -/
def component (d : ℝ) (m : Index → ℕ) (i : Index) :=
  flat ((m i : ℝ) / d ^ 3) (grid d i)

/-- A finite density array with prescribed integer mean cell populations. -/
def arrayDensity (d : ℝ) (F : Finset Index) (m : Index → ℕ) (x : X) :=
  ∑ i ∈ F, component d m i x

variable {d : ℝ} {F : Finset Index} {m : Index → ℕ} {x : X}

lemma grid_volume (hd : 0 < d) (i : Index) : volume.real (grid d i) = d ^ 3 := by
  rw [Measure.real, grid, cell_volume _ hd.le, ENNReal.toReal_ofReal (by positivity)]

lemma component_profile (hd : 0 < d) (m : Index → ℕ) (i : Index) :
    Profile (component d m i) := by
  refine flat_profile (cell_measurable _ _) ?_ (cell_full _ hd.le) (by positivity)
    (m := m i) ?_
  · rw [grid, cell_volume _ hd.le]
    exact ENNReal.ofReal_ne_top
  · rw [grid_volume hd, mul_div_cancel₀ _ (by positivity)]

lemma array_value (hd : 0 < d) (F : Finset Index) (m : Index → ℕ) (x : X) :
    arrayDensity d F m x =
      if locate d x ∈ F then (m (locate d x) : ℝ) / d ^ 3 else 0 := by
  have hz (i : Index) (hi : i ≠ locate d x) : component d m i x = 0 :=
    by rw [component, flat, indicator_of_notMem (mt (mem_grid hd).mp (Ne.symm hi))]
  rw [arrayDensity]
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem _ h (fun i _ hi ↦ hz i hi)]
    rw [component, flat, indicator_of_mem ((mem_grid hd).mpr rfl)]
  exact Finset.sum_eq_zero fun i hi ↦ hz i (by rintro rfl; contradiction)

lemma array_bounded (hd : 0 < d) (F : Finset Index) (m : Index → ℕ) :
    Bornology.IsBounded (Function.support (arrayDensity d F m)) := by
  have h : Bornology.IsBounded (⋃ i ∈ F, grid d i) := by
    refine (Bornology.isBounded_biUnion_finset F).mpr fun i _ ↦ Metric.isBounded_iff.mpr ?_
    exact ⟨2 * d, fun _ hx _ hy ↦ grid_size hd hy hx⟩
  apply h.subset
  intro x hx
  have hm : locate d x ∈ F := by
    by_contra hn
    exact hx (by rw [array_value hd, ite_eq_right hn])
  exact mem_iUnion₂.mpr ⟨_, hm, (mem_grid hd).mpr rfl⟩

lemma array_continuous (hd : 0 < d) (F : Finset Index) (m : Index → ℕ) :
    ∀ᵐ x, ContinuousAt (arrayDensity d F m) x := by
  have hh : ∀ᵐ x, ∀ i, x ∈ grid d i → grid d i ∈ 𝓝 x :=
    ae_all_iff.mpr fun i ↦ cell_full (corner d i) hd.le
  filter_upwards [hh] with x hx
  apply (tendsto_const_nhds (x := arrayDensity d F m x)).congr'
  filter_upwards [hx (locate d x) ((mem_grid hd).mpr rfl)] with y hy
  rw [array_value hd, array_value hd, (mem_grid hd).mp hy]

lemma array_profile (hd : 0 < d) (F : Finset Index) (m : Index → ℕ) :
    Profile (arrayDensity d F m) := by
  have h := component_profile hd m
  refine ⟨fun x ↦ Finset.sum_nonneg fun i _ ↦ (h i).nonneg x,
    Finset.measurable_fun_sum _ fun i _ ↦ (h i).measurable,
    integrable_finsetSum _ fun i _ ↦ (h i).integrable, ?_, ?_,
    (array_continuous hd F m).mono fun _ hx ↦ hx.lowerSemicontinuousAt⟩
  · refine ⟨∑ i ∈ F, (m i : ℝ) / d ^ 3, Finset.sum_nonneg fun _ _ ↦ by positivity,
      fun x ↦ Finset.sum_le_sum fun i _ ↦ ?_⟩
    by_cases hx : x ∈ grid d i
    · rw [component, flat, indicator_of_mem hx]
    rw [component, flat, indicator_of_notMem hx]
    positivity
  · refine ⟨∑ i ∈ F, m i, ?_⟩
    unfold arrayDensity
    rw [integral_finsetSum _ (fun i _ ↦ (h i).integrable), Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [component, flat,
      integral_indicator_const _ (show MeasurableSet (grid d i) from cell_measurable _ _),
      smul_eq_mul,
      grid_volume hd, mul_div_cancel₀ _ (by positivity)]

lemma array_power (hd : 0 < d) (F : Finset Index) (m : Index → ℕ) :
    (∫ x, arrayDensity d F m x ^ (4 / 3 : ℝ)) =
      ∑ i ∈ F, ∫ x, component d m i x ^ (4 / 3 : ℝ) := by
  rw [← integral_finsetSum _ (fun i _ ↦ (component_profile hd m i).power)]
  apply integral_congr_ae
  filter_upwards with x
  have hz (i : Index) (hi : i ≠ locate d x) : component d m i x ^ (4 / 3 : ℝ) = 0 := by
    rw [component, flat, indicator_of_notMem (mt (mem_grid hd).mp (Ne.symm hi)),
      Real.zero_rpow (by norm_num)]
  rw [array_value hd]
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem _ h (fun i _ hi ↦ hz i hi), component, flat,
      indicator_of_mem ((mem_grid hd).mpr rfl)]
  rw [Finset.sum_eq_zero fun i hi ↦ hz i (by rintro rfl; contradiction),
    Real.zero_rpow (by norm_num)]

end QM.ManyBody.UniformGas
end
