/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.BoseCubic.Gap

/-!
# Spontaneous order on periodic cubic lattices

## Main results

* `fixed_source` passes the gap, coherent amplitude and depletion to bulk.
* `order_of_limits` computes both observables in both orders of limits.
-/

namespace DFT.Lattice.Bridge.BoseCloud.Cubic

open QM.ManyBody.BoseMode Filter Topology Set Real
noncomputable section

/-- Incoherent density evaluated at the solution of the number equation. -/
def incoherent (P : Profile) (ρ h : ℝ) := P.D (gap P ρ h)

variable {β ρ h : ℝ} (hb : 0 < β) (hr : 0 < ρ)

private lemma balance (P : Profile) (hr : 0 < ρ) (hh : 0 < h) :
    incoherent P ρ h = ρ - amplitude P ρ h ^ 2 :=
  eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (number_equation P hr hh).2)

private lemma removal (P : Profile) (hr : 0 < ρ) {z : ℝ}
    (ht : Tendsto (amplitude P ρ) (𝓝[>] 0) (𝓝 z)) :
    Tendsto (incoherent P ρ) (𝓝[>] 0) (𝓝 (ρ - z ^ 2)) := by
  apply (tendsto_const_nhds.sub (ht.pow 2)).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (balance P hr hh).symm

include hb hr

theorem fixed_source (hh : 0 < h) :
    Tendsto (fun n ↦ gap (box hb n).toProfile ρ h) atTop (𝓝 (gap (bulk hb) ρ h)) ∧
    Tendsto (fun n ↦ amplitude (box hb n).toProfile ρ h) atTop (𝓝 (amplitude (bulk hb) ρ h)) ∧
    Tendsto (fun n ↦ incoherent (box hb n).toProfile ρ h) atTop
      (𝓝 (incoherent (bulk hb) ρ h)) := by
  have hc := fun x hx ↦ thermodynamic_limit (e := x) hb hx
  have ht := amplitude_limit (bulk hb) (F := box hb) hc hr hh
  refine ⟨gap_limit (bulk hb) (F := box hb) hc hr hh, ht, ?_⟩
  simp_rw [balance _ hr hh]
  exact tendsto_const_nhds.sub (ht.pow 2)

/-- The amplitude is selected by the source phase. Excess density is coherent
only when the volume limit precedes source removal. -/
theorem order_of_limits :
    (∀ n, Tendsto (amplitude (box hb n).toProfile ρ) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (incoherent (box hb n).toProfile ρ) (𝓝[>] 0) (𝓝 ρ)) ∧
    Tendsto (amplitude (bulk hb) ρ) (𝓝[>] 0) (𝓝 (√(max (ρ - cloud β 0) 0))) ∧
    Tendsto (incoherent (bulk hb) ρ) (𝓝[>] 0) (𝓝 (min ρ (cloud β 0))) := by
  have ht := finite_critical (bulk hb) hr (saturation hb)
  refine ⟨fun n ↦ ?_, ht, ?_⟩
  · have hh := source_first (box hb n) hr
    exact ⟨hh, by simpa using removal _ hr hh⟩
  · have he := removal _ hr ht
    have hh : ρ - max (ρ - cloud β 0) 0 = min ρ (cloud β 0) := by
      rcases le_total ρ (cloud β 0) with h | h
      · rw [max_eq_right (sub_nonpos.mpr h), sub_zero, min_eq_left h]
      · rw [max_eq_left (sub_nonneg.mpr h), sub_sub_cancel, min_eq_right h]
    rw [sq_sqrt (le_max_right _ _), hh] at he
    exact he

end
end DFT.Lattice.Bridge.BoseCloud.Cubic
