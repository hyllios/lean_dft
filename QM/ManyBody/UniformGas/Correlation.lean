/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.UniformGas.Reduction
import QM.ManyBody.UniformGas.Contrast

/-!
# Energy gained by coupling cells

## Main results

* `gain_nonneg` compares the independent and unrestricted searches.
* `correlation_criterion` characterizes the classical LDA limit by the
  disappearance of this normalized gain on every fixed integer array.
* `equal_populations` proves the criterion for arrays of one height.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Real Topology
open QM.ManyBody.Localization.Interface

namespace QM.ManyBody.UniformGas

variable {d : ℝ} {F : Finset Index} {m : Index → ℕ}

/-- The gain in normalized energy when the full search can correlate cells
and fluctuate their populations at fixed total particle number. -/
def gain (d : ℝ) (F : Finset Index) (m : Index → ℕ) (n : ℕ) :=
  (∑ i ∈ F, normalized (component d m i) n) - normalized (arrayDensity d F m) n

private lemma dense_array (hd : 0 < d) (F : Finset Index) (m : Index → ℕ) (n : ℕ) :
    dense (arrayDensity d F m) n = ∑ i ∈ F, dense (component d m i) n := by
  simp only [dense, ← Finset.smul_sum]
  congr 1
  ext s hs
  rw [sum_apply]
  simp only [measure, withDensity_apply _ hs, arrayDensity,
    ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ (component_profile hd m i).nonneg _)]
  exact lintegral_finsetSum _ fun i _ ↦ (component_profile hd m i).measurable.ennreal_ofReal

theorem gain_nonneg (hd : 0 < d) (F : Finset Index) (m : Index → ℕ) (n : ℕ) :
    0 ≤ gain d F m n := by
  have he := (finite_search F (fun i ↦ dense (component d m i) n)
    (fun i _ ↦ (component_profile hd m i).available n)).2
  simp only [gain, normalized, dense_array hd, ← Finset.sum_div]
  exact sub_nonneg.mpr (div_le_div_of_nonneg_right he (by positivity))

private lemma component_limit (hd : 0 < d) {i : Index} (hm : 0 < m i) :
    LocalLimit (component d m i) := by
  have g := component_profile hd m i
  apply tendsto_order.mpr
  refine ⟨?_, fun _ hb ↦ high_density g hb⟩
  intro a ha
  have hg : MeasurableSet (grid d i) := cell_measurable _ _
  rw [component, flat_integral hg, grid_volume hd] at ha
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact ha.trans_le (flat_lower hd (by positivity) hn (g.available n))

/-- The independent-cell value has the correct limit at every fixed grid. -/
theorem independent_limit (hd : 0 < d) (hm : ∀ i ∈ F, 0 < m i) :
    Tendsto (fun n ↦ ∑ i ∈ F, normalized (component d m i) n) atTop
      (𝓝 (bulk * (∫ x, arrayDensity d F m x ^ (4 / 3 : ℝ)))) := by
  rw [array_power hd, Finset.mul_sum]
  exact tendsto_finsetSum F fun i hi ↦ component_limit hd (hm i hi)

lemma array_criterion (hd : 0 < d) (hm : ∀ i ∈ F, 0 < m i) :
    LocalLimit (arrayDensity d F m) ↔ Tendsto (gain d F m) atTop (𝓝 0) := by
  have ht := independent_limit hd hm
  constructor
  · intro h
    have hh := ht.sub h
    rw [sub_self] at hh
    exact hh
  · intro h
    simpa only [LocalLimit, gain, sub_sub_cancel, sub_zero] using ht.sub h

/-- This equivalence leaves the unequal-population correlation estimate open. -/
theorem correlation_criterion : ClassicalLDA ↔
    ∀ (d : ℝ) (F : Finset Index) (m : Index → ℕ), 0 < d → (∀ i ∈ F, 0 < m i) →
      Tendsto (gain d F m) atTop (𝓝 0) := by
  rw [grid_reduction]
  exact ⟨fun h d F m hd hm ↦ (array_criterion hd hm).mp (h d F m hd hm),
    fun h d F m hd hm ↦ (array_criterion hd hm).mpr (h d F m hd hm)⟩

/-- Even for touching cells and disconnected unions, a common population
makes the normalized correlation gain vanish in the limit. -/
theorem equal_populations (hd : 0 < d) {k : ℕ} (hk : 0 < k)
    (he : ∀ i ∈ F, m i = k) : Tendsto (gain d F m) atTop (𝓝 0) := by
  apply (array_criterion hd (fun i hi ↦ (he i hi).symm ▸ hk)).mp
  let c := (k : ℝ) / d ^ 3
  have hc : 0 < c := by unfold c; positivity
  let ρ := arrayDensity d F m
  have hv (x : X) : ρ x = 0 ∨ ρ x = c := by
    unfold ρ
    rw [array_value hd]
    split_ifs with h
    · exact Or.inr (by rw [he _ h])
    exact Or.inl rfl
  have hb (x : X) : ρ x ≤ c := (hv x).elim (fun h ↦ h.trans_le hc.le) Eq.le
  have hz : (fun x ↦ deficit c (ρ x)) = fun x ↦ ρ x ^ (4 / 3 : ℝ) := by
    funext x
    rcases hv x with h | h <;> simp [h, deficit, Real.zero_rpow (by norm_num : (4 / 3 : ℝ) ≠ 0)]
  have g := array_profile hd F m
  apply tendsto_order.mpr
  refine ⟨?_, fun _ ha ↦ high_density g ha⟩
  intro a ha
  exact profile_lower g (array_bounded hd F m) (array_continuous hd F m) hc hb (by rwa [hz])

end QM.ManyBody.UniformGas
end
