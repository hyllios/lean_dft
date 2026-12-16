/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.UniformGas.Array

/-!
# Approximation from above on a finite grid

## Main results

* `peak_limit` gives pointwise convergence at continuity points.
* `active_finite` bounds the set of occupied cells for each mesh.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Real Topology
open QM.ManyBody.Localization.Interface

namespace QM.ManyBody.UniformGas

variable {ρ : X → ℝ} {d : ℝ} {i : Index} {x : X}

/-- Cell supremum for a majorizing profile. -/
def peak (ρ : X → ℝ) (d : ℝ) (i : Index) := sSup (ρ '' grid d i)

lemma peak_nonneg (h : Profile ρ) (d : ℝ) (i : Index) : 0 ≤ peak ρ d i :=
  Real.sSup_nonneg (forall_mem_image.mpr fun x _ ↦ h.nonneg x)

lemma le_peak (h : Profile ρ) (hx : x ∈ grid d i) : ρ x ≤ peak ρ d i := by
  obtain ⟨M, _, hm⟩ := h.bounded
  exact le_csSup ⟨M, forall_mem_image.mpr fun y _ ↦ hm y⟩ (mem_image_of_mem _ hx)

lemma peak_le (hx : x ∈ grid d i) {M : ℝ} (hb : ∀ y ∈ grid d i, ρ y ≤ M) :
    peak ρ d i ≤ M :=
  csSup_le ⟨_, mem_image_of_mem ρ hx⟩ (forall_mem_image.mpr hb)

lemma peak_witness (hp : 0 < peak ρ d i) : ∃ y ∈ grid d i, 0 < ρ y := by
  by_contra! h
  exact hp.not_ge (Real.sSup_nonpos (forall_mem_image.mpr h))

lemma peak_limit (h : Profile ρ) (hx : ContinuousAt ρ x) :
    Tendsto (fun r ↦ peak ρ r (locate r x)) (𝓝[>] 0) (𝓝 (ρ x)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_mem_nhdsWithin] with r hr
    exact ha.trans_le (le_peak h ((mem_grid hr).mpr rfl))
  · intro b hb
    obtain ⟨a, ha, hab⟩ := exists_between hb
    obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp (hx.eventually (gt_mem_nhds ha))
    filter_upwards [eventually_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (half_pos hε))] with r hr hs
    have hm : x ∈ grid r (locate r x) := (mem_grid hr).mpr rfl
    exact lt_of_le_of_lt (peak_le hm fun _ hy ↦
      (he ((grid_size hr hm hy).trans_lt (by linarith))).le) hab

lemma active_finite (hs : Bornology.IsBounded (Function.support ρ)) (hd : 0 < d) :
    {i | 0 < peak ρ d i}.Finite := by
  obtain ⟨R, hR⟩ := hs.subset_closedBall 0
  have hf : {i : Index | ∀ j, i j ∈ Icc ⌈-R / d⌉ ⌈R / d⌉}.Finite :=
    Set.Finite.pi' fun _ ↦ finite_Icc _ _
  apply hf.subset
  intro i hi
  obtain ⟨x, hx, hp⟩ := peak_witness hi
  rw [← (mem_grid hd).mp hx]
  have hb := hR (show x ∈ Function.support ρ from hp.ne')
  rw [Metric.mem_closedBall, dist_zero_right] at hb
  intro j
  have he := (PiLp.norm_apply_le x j).trans hb
  rw [Real.norm_eq_abs, abs_le] at he
  exact ⟨Int.ceil_mono (div_le_div_of_nonneg_right he.1 hd.le),
    Int.ceil_mono (div_le_div_of_nonneg_right he.2 hd.le)⟩

end QM.ManyBody.UniformGas
end
