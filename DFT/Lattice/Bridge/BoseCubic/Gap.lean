/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.BoseCubic.Limit

/-!
# The gap when the source is removed

## Main results

* `edge` gives the limiting gap, including the critical density.
* `joint_gap` allows arbitrary simultaneous volume and source limits.
* `bulk_gap` and `box_gap` remove the source after and before taking volume.
-/

namespace DFT.Lattice.Bridge.BoseCloud.Cubic

open QM.ManyBody.BoseMode Filter Topology Set Real
noncomputable section

variable {β ρ : ℝ} (hb : 0 < β) (hr : 0 < ρ)

include hb hr in
theorem unsaturated (hl : ρ < cloud β 0) : ∃! e, 0 < e ∧ cloud β e = ρ := by
  obtain ⟨b, hp, hu⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((decay hb).eventually (gt_mem_nhds hr))).exists
  obtain ⟨e, he, heq⟩ := intermediate_value_Icc' hp.le
    ((continuous_cloud hb).mono Icc_subset_Ici_self) (show ρ ∈ _ from ⟨hu.le, hl.le⟩)
  have he' : 0 < e := lt_of_le_of_ne he.1 (by rintro rfl; exact hl.ne heq.symm)
  exact ⟨e, ⟨he', heq⟩, fun x hx ↦ (strict hb).injOn (mem_Ici.mpr hx.1.le)
    (mem_Ici.mpr he'.le) (hx.2.trans heq.symm)⟩

/-- At or above saturation the limiting gap is zero. -/
def edge (β ρ : ℝ) :=
  if ρ < cloud β 0 then Classical.epsilon (fun e ↦ 0 < e ∧ cloud β e = ρ) else 0

include hb hr in
lemma edge_spec (hl : ρ < cloud β 0) :
    0 < edge β ρ ∧ cloud β (edge β ρ) = ρ := by
  rw [edge, ite_eq_left hl]
  exact Classical.epsilon_spec (unsaturated hb hr hl).exists

lemma edge_zero (hl : cloud β 0 ≤ ρ) : edge β ρ = 0 := by
  rw [edge, ite_eq_right (not_lt.mpr hl)]

private lemma total_anti (P : Profile) {h : ℝ} (hh : 0 ≤ h) :
    AntitoneOn (total P h) (Ioi 0) := by
  intro x hx y hy hxy
  exact add_le_add (pow_le_pow_left₀ (div_nonneg hh (le_of_lt hy))
    (div_le_div_of_nonneg_left hh hx hxy) 2) (P.anti hx hy hxy)

/-- Compare the number equation at fixed positive test energies on either side
of the limiting gap. No convergence of the density at zero is needed. -/
private lemma bracket {α : Type*} {l : Filter α} {P : α → Profile} {h : α → ℝ}
    {D : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (low : ∀ x, 0 < x → x < a → ρ < D x) (high : ∀ x, a < x → D x < ρ)
    (conv : ∀ x, 0 < x → Tendsto (fun i ↦ (P i).D x) l (𝓝 (D x)))
    (hs : Tendsto h l (𝓝 0)) (hh : ∀ᶠ i in l, 0 ≤ h i)
    (eq : ∀ᶠ i in l, 0 < gap (P i) ρ (h i) ∧ total (P i) (h i) (gap (P i) ρ (h i)) = ρ) :
    Tendsto (fun i ↦ gap (P i) ρ (h i)) l (𝓝 a) := by
  have ht (x : ℝ) (hx : 0 < x) : Tendsto (fun i ↦ total (P i) (h i) x) l (𝓝 (D x)) := by
    simpa [total] using (((hs.div_const x).pow 2).add (conv x hx))
  apply tendsto_order.mpr
  constructor
  · intro x hx
    by_cases hp : 0 < x
    · filter_upwards [eq, hh, (ht x hp).eventually (lt_mem_nhds (low x hp hx))]
        with i he hi hu
      exact lt_of_not_ge fun hge ↦ hu.not_ge ((total_anti _ hi he.1 hp hge).trans_eq he.2)
    filter_upwards [eq] with i he
    exact (le_of_not_gt hp).trans_lt he.1
  intro x hx
  have hp := ha.trans_lt hx
  filter_upwards [eq, hh, (ht x hp).eventually (gt_mem_nhds (high x hx))] with i he hi hu
  exact lt_of_not_ge fun hge ↦ hu.not_ge (he.2.symm.trans_le (total_anti _ hi hp he.1 hge))

include hb hr

private lemma to_edge {α : Type*} {l : Filter α} {P : α → Profile} {h : α → ℝ}
    (conv : ∀ x, 0 < x → Tendsto (fun i ↦ (P i).D x) l (𝓝 (cloud β x)))
    (hs : Tendsto h l (𝓝 0)) (hh : ∀ᶠ i in l, 0 ≤ h i)
    (eq : ∀ᶠ i in l, 0 < gap (P i) ρ (h i) ∧ total (P i) (h i) (gap (P i) ρ (h i)) = ρ) :
    Tendsto (fun i ↦ gap (P i) ρ (h i)) l (𝓝 (edge β ρ)) := by
  rcases lt_or_ge ρ (cloud β 0) with hl | hl
  · obtain ⟨hp, he⟩ := edge_spec hb hr hl
    apply bracket hp.le _ _ conv hs hh eq
    · intro x hx hu
      exact he.symm.trans_lt (strict hb (mem_Ici.mpr hx.le) (mem_Ici.mpr hp.le) hu)
    · intro x hx
      exact (strict hb (mem_Ici.mpr hp.le) (mem_Ici.mpr (hp.trans hx).le) hx).trans_eq he
  rw [edge_zero hl]
  apply bracket le_rfl _ _ conv hs hh eq
  · exact fun _ hx hx' ↦ (hx.not_ge hx'.le).elim
  · intro x hx
    exact (strict hb (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx).trans_le hl

/-- The gap has a common limit along all paths with vanishing nonnegative source. -/
theorem joint_gap {α : Type*} {l : Filter α} {N : α → ℕ} {h : α → ℝ}
    (hn : Tendsto N l atTop) (hs : Tendsto h l (𝓝 0)) (hh : ∀ᶠ i in l, 0 ≤ h i) :
    Tendsto (fun i ↦ gap (box hb (N i)).toProfile ρ (h i)) l (𝓝 (edge β ρ)) :=
  to_edge hb hr (P := fun i ↦ (box hb (N i)).toProfile)
    (fun _ hx ↦ (thermodynamic_limit hb hx).comp hn) hs hh
    (hh.mono fun _ hi ↦ finite_equation _ hr hi)

theorem bulk_gap : Tendsto (gap (bulk hb) ρ) (𝓝[>] 0) (𝓝 (edge β ρ)) :=
  to_edge hb hr (P := fun _ ↦ bulk hb) (h := id) (fun _ _ ↦ tendsto_const_nhds)
    (tendsto_id.mono_left nhdsWithin_le_nhds)
    (Eventually.mono self_mem_nhdsWithin fun _ hx ↦ le_of_lt hx)
    (Eventually.mono self_mem_nhdsWithin fun _ hx ↦ number_equation _ hr hx)

theorem box_gap (n : ℕ) :
    Tendsto (gap (box hb n).toProfile ρ) (𝓝[>] 0) (𝓝 (gap (box hb n).toProfile ρ 0)) := by
  obtain ⟨hp, he⟩ := finite_equation (box hb n) hr le_rfl
  simp only [total, zero_div, zero_pow (by decide : 2 ≠ 0), zero_add] at he
  refine bracket (P := fun _ ↦ (box hb n).toProfile) (h := id) (D := (box hb n).D)
    hp.le ?_ ?_ (fun _ _ ↦ tendsto_const_nhds) (tendsto_id.mono_left nhdsWithin_le_nhds)
    (Eventually.mono self_mem_nhdsWithin fun _ hx ↦ le_of_lt hx)
    (Eventually.mono self_mem_nhdsWithin fun _ hx ↦ number_equation _ hr hx)
  · exact fun _ hx ha ↦ he.symm.trans_lt ((box hb n).strict hx hp ha)
  · exact fun _ hx ↦ ((box hb n).strict hp (hp.trans hx) hx).trans_eq he

theorem zero_gap_limit :
    Tendsto (fun n ↦ gap (box hb n).toProfile ρ 0) atTop (𝓝 (edge β ρ)) :=
  joint_gap hb hr tendsto_id tendsto_const_nhds (Eventually.of_forall fun _ ↦ le_rfl)

end
end DFT.Lattice.Bridge.BoseCloud.Cubic
