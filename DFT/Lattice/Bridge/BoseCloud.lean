/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Condensation at fixed density with excited modes

The thermal cloud includes the incoherent part of the lowest mode.
The hypotheses are imposed only at strictly positive gap. In particular
the finite-volume densities may diverge at zero even when the limiting
critical density is finite.

## Main results

* `exists_unique_gap` solves the number equation at finite volume.
* `gap_limit` and `amplitude_limit` pass to the thermodynamic limit.
* `finite_critical` and `infinite_critical` remove the source.
-/

namespace DFT.Lattice.Bridge.BoseCloud

open Filter Topology Set
noncomputable section

/-- Incoherent particle density as a function of positive gap. -/
structure Profile where
  D : ℝ → ℝ
  nonneg : ∀ x, 0 < x → 0 ≤ D x
  anti : AntitoneOn D (Ioi 0)
  cont : ContinuousOn D (Ioi 0)
  decay : Tendsto D atTop (𝓝 0)

/-- At fixed finite volume the thermal zero mode makes the density diverge. -/
structure FiniteProfile extends Profile where
  strict : StrictAntiOn D (Ioi 0)
  pole : Tendsto D (𝓝[>] 0) atTop

/-- Total density at source magnitude h and gap x. -/
def total (P : Profile) (h x : ℝ) := (h / x) ^ 2 + P.D x

variable {ρ h x y : ℝ} (P : Profile)

private lemma decreasing (hh : 0 < h) : StrictAntiOn (total P h) (Ioi 0) := by
  intro x hx y hy hxy
  exact add_lt_add_of_lt_of_le
    (pow_lt_pow_left₀ (div_lt_div_of_pos_left hh hx hxy) (div_pos hh hy).le (by decide : 2 ≠ 0))
    (P.anti hx hy hxy.le)

private lemma solve (h : ℝ) (hr : 0 < ρ) (hs : StrictAntiOn (total P h) (Ioi 0))
    (hl : ∃ a, 0 < a ∧ ρ ≤ total P h a) :
    ∃! x, 0 < x ∧ total P h x = ρ := by
  obtain ⟨a, ha, hl⟩ := hl
  have ht : Tendsto (total P h) atTop (𝓝 0) := by
    unfold total
    simpa using ((tendsto_id.const_div_atTop h).pow 2).add P.decay
  obtain ⟨b, hab, hu⟩ := ((eventually_ge_atTop a).and
    (ht.eventually (gt_mem_nhds hr))).exists
  have hc : ContinuousOn (total P h) (Icc a b) := by
    have hsub : Icc a b ⊆ Ioi 0 := fun _ hx => ha.trans_le hx.1
    exact ((continuousOn_const.div continuousOn_id
      (fun x (hx : x ∈ Icc a b) => (ha.trans_le hx.1).ne')).pow 2).add
      (P.cont.mono hsub)
  obtain ⟨e, he, heq⟩ := intermediate_value_Icc' hab hc (show ρ ∈ _ from ⟨hu.le, hl⟩)
  have he' := ha.trans_le he.1
  refine ⟨e, ⟨he', heq⟩, ?_⟩
  rintro y ⟨hy, ey⟩
  exact hs.injOn hy he' (ey.trans heq.symm)

theorem exists_unique_gap (F : FiniteProfile) (hr : 0 < ρ) (hh : 0 ≤ h) :
    ∃! x, 0 < x ∧ total F.toProfile h x = ρ := by
  apply solve _ h hr
  · intro x hx y hy hxy
    exact add_lt_add_of_le_of_lt (pow_le_pow_left₀ (div_nonneg hh (show 0 ≤ y from le_of_lt hy))
      (div_le_div_of_nonneg_left hh hx hxy.le) 2) (F.strict hx hy hxy)
  have hx : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨a, ha, hl⟩ := (hx.and (F.pole.eventually (eventually_ge_atTop ρ))).exists
  exact ⟨a, ha, hl.trans (le_add_of_nonneg_left (sq_nonneg _))⟩

theorem positive_gap (hr : 0 < ρ) (hh : 0 < h) :
    ∃! x, 0 < x ∧ total P h x = ρ := by
  apply solve P h hr (decreasing P hh)
  have hp := div_pos hh (Real.sqrt_pos_of_pos hr)
  refine ⟨_, hp, ?_⟩
  rw [total, div_div_eq_mul_div, mul_div_cancel_left₀ _ hh.ne', Real.sq_sqrt hr.le]
  exact le_add_of_nonneg_right (P.nonneg _ hp)

/-- The positive solution, used only where existence has been proved. -/
def gap (P : Profile) (ρ h : ℝ) :=
  Classical.epsilon (fun x => 0 < x ∧ total P h x = ρ)

def amplitude (P : Profile) (ρ h : ℝ) := h / gap P ρ h

theorem number_equation (hr : 0 < ρ) (hh : 0 < h) :
    0 < gap P ρ h ∧ total P h (gap P ρ h) = ρ :=
  Classical.epsilon_spec (positive_gap P hr hh).exists

theorem finite_equation (F : FiniteProfile) (hr : 0 < ρ) (hh : 0 ≤ h) :
    0 < gap F.toProfile ρ h ∧ total F.toProfile h (gap F.toProfile ρ h) = ρ :=
  Classical.epsilon_spec (exists_unique_gap F hr hh).exists

variable {F : ℕ → FiniteProfile}
    (conv : ∀ x, 0 < x → Tendsto (fun n => (F n).D x) atTop (𝓝 (P.D x)))

include conv in
/-- Pointwise convergence at positive gaps suffices, even near a singular endpoint. -/
theorem gap_limit (hr : 0 < ρ) (hh : 0 < h) :
    Tendsto (fun n => gap (F n).toProfile ρ h) atTop (𝓝 (gap P ρ h)) := by
  obtain ⟨he, heq⟩ := number_equation P hr hh
  have ht (x : ℝ) (hx : 0 < x) :
      Tendsto (fun n => total (F n).toProfile h x) atTop (𝓝 (total P h x)) :=
    tendsto_const_nhds.add (conv x hx)
  apply tendsto_order.mpr
  constructor
  · intro x hx
    by_cases h0 : 0 < x
    · have hlt : ρ < total P h x := heq ▸ decreasing P hh h0 he hx
      filter_upwards [(ht x h0).eventually (lt_mem_nhds hlt)] with n hn
      obtain ⟨hp, hq⟩ := number_equation (F n).toProfile hr hh
      exact ((decreasing (F n).toProfile hh).lt_iff_gt hp h0).mp (hq.trans_lt hn)
    exact Eventually.of_forall fun n => (le_of_not_gt h0).trans_lt
      (number_equation (F n).toProfile hr hh).1
  intro x hx
  have h0 := he.trans hx
  have hlt : total P h x < ρ := (decreasing P hh he h0 hx).trans_eq heq
  filter_upwards [(ht x h0).eventually (gt_mem_nhds hlt)] with n hn
  obtain ⟨hp, hq⟩ := number_equation (F n).toProfile hr hh
  exact ((decreasing (F n).toProfile hh).lt_iff_gt h0 hp).mp (lt_of_lt_of_eq hn hq.symm)

include conv in
theorem amplitude_limit (hr : 0 < ρ) (hh : 0 < h) :
    Tendsto (fun n => amplitude (F n).toProfile ρ h) atTop (𝓝 (amplitude P ρ h)) :=
  tendsto_const_nhds.div (gap_limit P conv hr hh) (number_equation P hr hh).1.ne'

private lemma small_gap {a : ℝ} (ha : 0 < a) :
    Tendsto (fun h => h / a) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa using (tendsto_id.mono_left
      (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))).div_const a
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact div_pos hh ha

private lemma below (hr : 0 < ρ) (hh : 0 < h) {a : ℝ} (ha : 0 < a)
    (hu : ρ < a ^ 2 + P.D (h / a)) : amplitude P ρ h < a := by
  obtain ⟨he, heq⟩ := number_equation P hr hh
  have hl : h / a < gap P ρ h := by
    apply ((decreasing P hh).lt_iff_gt (a := gap P ρ h) (b := h / a) he (div_pos hh ha)).mp
    rw [heq, total, div_div_eq_mul_div, mul_div_cancel_left₀ _ hh.ne']
    exact hu
  exact (div_lt_iff₀ he).mpr ((div_lt_iff₀' ha).mp hl)

/-- This covers removal at any finite volume, and also a limiting cloud
with no finite saturation density. -/
theorem infinite_critical (hr : 0 < ρ) (hp : Tendsto P.D (𝓝[>] 0) atTop) :
    Tendsto (amplitude P ρ) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact ha.trans (div_pos hh (number_equation P hr hh).1)
  intro a ha
  filter_upwards [self_mem_nhdsWithin,
    (hp.comp (small_gap ha)).eventually (eventually_gt_atTop ρ)] with h hh h'
  exact below P hr hh ha (lt_add_of_nonneg_of_lt (sq_nonneg _) h')

theorem source_first (F : FiniteProfile) (hr : 0 < ρ) :
    Tendsto (amplitude F.toProfile ρ) (𝓝[>] 0) (𝓝 0) :=
  infinite_critical F.toProfile hr F.pole

/-- Only the excess density above the cloud capacity becomes coherent. -/
theorem finite_critical (hr : 0 < ρ) {c : ℝ} (hc : Tendsto P.D (𝓝[>] 0) (𝓝 c)) :
    Tendsto (amplitude P ρ) (𝓝[>] 0) (𝓝 (Real.sqrt (max (ρ - c) 0))) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with h hh
    obtain ⟨he, heq⟩ := number_equation P hr hh
    have hl : P.D (gap P ρ h) ≤ c := by
      apply ge_of_tendsto hc
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds he)] with x hx hx'
      exact P.anti hx he (le_of_lt hx')
    apply ha.trans_le
    rw [Real.sqrt_le_iff]
    refine ⟨(div_pos hh he).le, max_le ?_ (sq_nonneg _)⟩
    change ρ - c ≤ (h / gap P ρ h) ^ 2
    unfold total at heq
    linarith
  intro a ha
  have hp := (Real.sqrt_nonneg _).trans_lt ha
  have hl := (le_max_left (ρ - c) 0).trans_lt ((Real.sqrt_lt' hp).mp ha)
  have ht := (tendsto_const_nhds (x := a ^ 2)).add (hc.comp (small_gap hp))
  filter_upwards [self_mem_nhdsWithin, ht.eventually (lt_mem_nhds (sub_lt_iff_lt_add.mp hl))]
    with h hh hh'
  exact below P hr hh hp hh'

end
end DFT.Lattice.Bridge.BoseCloud
