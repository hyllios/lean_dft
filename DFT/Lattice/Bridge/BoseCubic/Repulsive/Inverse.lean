/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.BoseCubic.Repulsive.Order
import DFT.Lattice.Bridge.BoseCubic.Sites

/-!
# A nonzero auxiliary source after removal of the physical source

## Main results

* `site_fit` identifies the unique site fields at the prescribed mean density.
* `field_limit` takes the volume limit in the inverse.
* `survival` proves that the ideal source remains strictly positive.
-/

namespace DFT.Lattice.Bridge.BoseCloud.Cubic.Repulsive

open Filter Topology Set Real
noncomputable section
open QM.ManyBody.Bose.Repulsive

variable {β u h : ℝ} (hb : 0 < β) (hu : 0 < u)

/-- Gap and intensive real linear source of the ideal reference. -/
def auxiliary (hb : 0 < β) (h : ℝ) (j : ℕ) (μ : ℝ) : ℝ × ℝ :=
  let e := gap (box hb (grid j)).toProfile (incoherentData β h j μ) 0
  (e, e * coherent β h j μ)

def bulkFields (β u h : ℝ) : ℝ × ℝ :=
  let e := edge β (population β (chemical β u h))
  (e, e * order β u h)

theorem site_fit {μ : ℝ} {j : ℕ} (hm : Calibrated β u h j μ)
    (hd : 0 < incoherentData β h j μ)
    (p : (Site (grid j) → ℝ) × (Site (grid j) → ℂ)) :
    BoseLattice.Thermal (hopping (grid j)) β (fun _ ↦ target β u)
      (fun _ ↦ (coherent β h j μ : ℂ)) p ↔
    p = ((fun _ ↦ 6 + (auxiliary hb h j μ).1), fun _ ↦ ((auxiliary hb h j μ).2 : ℂ)) := by
  have he : ‖(coherent β h j μ : ℂ)‖ ^ 2 + incoherentData β h j μ = target β u := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, incoherentData, hm.2, add_sub_cancel]
  have ht := site_inverse hb hd (coherent β h j μ : ℂ) p
  simpa only [he, fields, onsite, inverse, auxiliary, Complex.ofReal_mul] using ht

include hb in
private lemma roots {α : Type*} {l : Filter α} {D : α → ℝ → ℝ} {d e : α → ℝ} {b : ℝ}
    (hp : 0 < b) (hl : b < cloud β 0)
    (hc : ∀ x, 0 < x → Tendsto (fun i ↦ D i x) l (𝓝 (cloud β x)))
    (ht : Tendsto d l (𝓝 b))
    (hr : ∀ᶠ i in l, StrictAntiOn (D i) (Ioi 0) ∧ 0 < e i ∧ D i (e i) = d i) :
    Tendsto e l (𝓝 (edge β b)) := by
  obtain ⟨hg, he⟩ := edge_spec hb hp hl
  apply tendsto_order.mpr
  constructor
  · intro x hx
    by_cases h : 0 < x
    · have hh := he.symm.trans_lt (Cubic.strict hb (mem_Ici.mpr h.le) (mem_Ici.mpr hg.le) hx)
      filter_upwards [hr, ht.eventually_lt (hc x h) hh] with i hi hu'
      exact (hi.1.lt_iff_gt hi.2.1 h).mp (hi.2.2.trans_lt hu')
    exact hr.mono fun _ hi ↦ (le_of_not_gt h).trans_lt hi.2.1
  intro x hx
  have h := hg.trans hx
  have hh := (Cubic.strict hb (mem_Ici.mpr hg.le) (mem_Ici.mpr h.le) hx).trans_eq he
  filter_upwards [hr, (hc x h).eventually_lt ht hh] with i hi hu'
  exact (hi.1.lt_iff_gt h hi.2.1).mp (hu'.trans_eq hi.2.2.symm)

include hb hu

theorem field_limit (hl : population β u < cloud β 0) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), (∀ᶠ j in atTop, ∃ μ, Calibrated β u h j μ) ∧
      ∀ μ : ℕ → ℝ, (∀ᶠ j in atTop, Calibrated β u h j (μ j)) →
      (∀ᶠ j in atTop, 0 < incoherentData β h j (μ j)) ∧
      Tendsto (fun j ↦ auxiliary hb h j (μ j)) atTop (𝓝 (bulkFields β u h)) := by
  filter_upwards [fixed_density hb hu, solution hb hu] with h hh hs
  refine ⟨hh.1, fun μ hm ↦ ?_⟩
  obtain ⟨ha, hd⟩ := hh.2 μ hm
  have hp := population_pos hb (chemical β u h)
  have he := (population_mono hb hs.1.2).trans_lt hl
  have hi := hd.eventually (lt_mem_nhds hp)
  have ht : Tendsto (fun j ↦ (auxiliary hb h j (μ j)).1) atTop
      (𝓝 (edge β (population β (chemical β u h)))) := by
    refine roots hb (D := fun j ↦ (box hb (grid j)).D) hp he
      (fun _ hx ↦ (thermodynamic_limit hb hx).comp grid_limit) hd ?_
    filter_upwards [hi] with j hj
    obtain ⟨hg, hq⟩ := finite_equation (box hb (grid j)) hj le_rfl
    simp only [total, zero_div, zero_pow (by decide : 2 ≠ 0), zero_add] at hq
    exact ⟨(box hb (grid j)).strict, hg, hq⟩
  exact ⟨hi, ht.prodMk_nhds (ht.mul ha)⟩

theorem survival (hl : population β u < cloud β 0) :
    ∃ e, 0 < e ∧ cloud β e = population β u ∧ 0 < e * radius u ∧
      Tendsto (bulkFields β u) (𝓝[>] 0) (𝓝 (e, e * radius u)) ∧
      Tendsto (fun h ↦ 6 + (bulkFields β u h).1) (𝓝[>] 0) (𝓝 (6 + e)) := by
  have hp := population_pos hb u
  obtain ⟨hg, he⟩ := edge_spec hb hp hl
  have ht : Tendsto (fun h ↦ (bulkFields β u h).1) (𝓝[>] 0)
      (𝓝 (edge β (population β u))) := by
    refine roots hb (D := fun _ ↦ cloud β) hp hl (fun _ _ ↦ tendsto_const_nhds)
      (depletion_limit hb hu) ?_
    filter_upwards [solution hb hu] with h hs
    exact ⟨(Cubic.strict hb).mono Ioi_subset_Ici_self, edge_spec hb (population_pos hb _)
      ((population_mono hb hs.1.2).trans_lt hl)⟩
  exact ⟨_, hg, he, mul_pos hg (radius_pos hu), ht.prodMk_nhds (ht.mul (removal hb hu).2),
    tendsto_const_nhds.add ht⟩

end
end DFT.Lattice.Bridge.BoseCloud.Cubic.Repulsive
