/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.PairingSelection
import DFT.Lattice.Bridge.PairingBottom
import QM.ManyBody.Pairing.Reflection

/-!
# Ordered excitations of the paired dimer

## Main results

* `upper_eight` keeps half the levels at least |t| above the bottom.
* `edge_limits` determines both extreme spacings in thermal units.
* `rank_lower` proves that at least two levels survive.
* `rank_bound` bounds the rank of the selected state by eight for nonzero hopping.
-/

namespace DFT.Lattice.Bridge.PairedSites

open Matrix QM.ManyBody QM.Finite QM.Finite.SpectralCooling DFT.Scope Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

private abbrev Config := Finset (Fin 4)
private abbrev Idx := Fin (Fintype.card Config)

private lemma modes : Fintype.card Config = 16 := by simp [Fintype.card_finset]

private lemma width_eq (t : ℝ) (v : Source → ℝ) :
    let h := (fixedScope t).isHermitian_ham v
    width t v = energy h (Fin.rev 0) - energy h 0 := by
  intro h
  unfold width levels energy
  rw [Fin.rev_rev]
  congr 2

/-- At fixed hopping all of the upper half of the spectrum stays above the bottom. -/
theorem upper_eight (t : ℝ) (v : Source → ℝ) (i : Idx) (hi : 8 ≤ i.val) :
    let h := (fixedScope t).isHermitian_ham v
    |t| ≤ energy h i - energy h 0 := by
  intro h
  have hq : QuadraticFermion ((fixedScope t).ham v) :=
    reference_quadratic (hopping_hermitian t) (hop_quadratic.smul_real t) v
  have hr : i.rev ≤ i := by
    change Fintype.card Config - (i.val + 1) ≤ i.val
    have := modes
    omega
  apply le_trans _ (hq.upper_half h i hr)
  have hw : width t v = energy h (Fin.rev 0) - energy h 0 := width_eq t v
  rw [← hw]
  linarith only [width_lower t v]

private lemma fits (t : ℝ) :
    ∃ w : ℝ → Source → ℝ, ∀ β : ℝ, 0 < β →
      Matches (gibbs ((fixedScope t).ham (w β)) β) := by
  have hf (β : ℝ) : ∃ v, 0 < β → Matches (gibbs ((fixedScope t).ham v) β) := by
    by_cases h : 0 < β
    · obtain ⟨v, hv⟩ := thermal_exists _ (hopping_hermitian t) h
      exact ⟨v, fun _ => hv⟩
    exact ⟨0, fun hp => (h hp).elim⟩
  exact Classical.axiomOfChoice hf

/-- All eight upper levels have zero limiting probability. -/
theorem empty_upper {t : ℝ} (ht : t ≠ 0) (i : Idx) (hi : 8 ≤ i.val) :
    (coolingState t).M.H.eigenvalues₀ i = 0 := by
  obtain ⟨w, hw⟩ := fits t
  let H (β : ℝ) := (fixedScope t).ham (w β)
  have hh (β : ℝ) : (H β).IsHermitian := (fixedScope t).isHermitian_ham _
  have hx : (coolingState t).m.IsHermitian := (coolingState t).M.H
  have he : Tendsto (fun β => gibbs (H β) β) atTop (𝓝 (coolingState t).m) :=
    cooling_limit t w hw
  have hu : Tendsto (fun β => β * (energy (hh β) i - energy (hh β) 0)) atTop atTop := by
    apply tendsto_atTop_mono' _ _ (tendsto_id.atTop_mul_const (abs_pos.mpr ht))
    filter_upwards [eventually_gt_atTop 0] with β hb
    exact mul_le_mul_of_nonneg_left (upper_eight t (w β) i hi) hb.le
  apply le_antisymm
  · exact le_of_not_gt fun h => not_tendsto_nhds_of_tendsto_atTop hu _ (scaled_limit hh hx he i h)
  exact ge_of_tendsto (occupations hx he i) (by
    filter_upwards [eventually_gt_atTop 0] with β hb
    rw [gibbs_ordered (hh β) hb]
    exact (mul_pos (inv_pos.mpr (partitionFn_pos (hh β) β)) (Real.exp_pos _)).le)

/-- Cooling at any nonzero hopping discards at least half the Fock dimension. -/
theorem rank_bound {t : ℝ} (ht : t ≠ 0) : (coolingState t).m.rank ≤ 8 := by
  have hx : (coolingState t).m.IsHermitian := (coolingState t).M.H
  rw [hx.rank_eq_card_non_zero_eigs]
  let e : Config ≃ Idx := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  let f (j : {i // hx.eigenvalues i ≠ 0}) : Fin 8 :=
    ⟨(e j.val).val, lt_of_not_ge (fun h => j.property (empty_upper ht (e j.val) h))⟩
  have hf : Function.Injective f := by
    intro i j h
    exact Subtype.ext (e.injective (Fin.ext (congrArg (@Fin.val 8) h)))
  simpa using Fintype.card_le_of_injective f hf

/-- Index of the first excited level, counting multiplicity. -/
def secondLevel : Fin (Fintype.card (Finset (Fin 4))) := ⟨1, by rw [modes]; decide⟩

/-- The gap estimate applies to the actual sorted levels, even at crossings. -/
theorem first_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (t β : ℝ) (v : Source → ℝ), 0 < β →
      Matches (gibbs ((fixedScope t).ham v) β) →
      let h := (fixedScope t).isHermitian_ham v
      β * (energy h secondLevel - energy h 0) ≤ C := by
  have ho : Obstructed ground := no_completion
  obtain ⟨C, hc, h⟩ := ho.gap_bound ground_unit
  refine ⟨C, hc, fun t β v hb hm => ?_⟩
  intro ha
  let g := energy ha secondLevel - energy ha 0
  by_cases hg : 0 < g
  · obtain ⟨u, hu, hp⟩ := simple_of_spacing ha secondLevel rfl hg
    have hm' : Matches (fockDensity ground) := by
      obtain ⟨h₁, h₂⟩ := site_traces ground_unit
      exact ⟨by rw [← h₁, Complex.ofReal_re], by rw [← h₂, Complex.ofReal_re], rfl⟩
    have hd := (matches_iff _ (hopping_hermitian t) β v).mp hm
    have he := (data_iff _ (hopping_hermitian t) (pure_state ground_unit)).mpr hm'
    have hq := reference_quadratic (hopping_hermitian t) (hop_quadratic.smul_real t) v
    exact (le_div_iff₀' hb).mp (h _ (hopping_hermitian t) v β _ g u hb hq
      (hd.trans he.symm) hu hg.le hp)
  exact (mul_nonpos_of_nonneg_of_nonpos hb.le (le_of_not_gt hg)).trans hc.le

/-- Ordered probabilities of the limiting mixture. -/
def probability (t : ℝ) (i : Fin (Fintype.card (Finset (Fin 4)))) :=
  (coolingState t).M.H.eigenvalues₀ i

theorem first_two (t : ℝ) : 0 < probability t 0 ∧ 0 < probability t secondLevel := by
  obtain ⟨w, hw⟩ := fits t
  let H (β : ℝ) := (fixedScope t).ham (w β)
  have hh (β : ℝ) : (H β).IsHermitian := (fixedScope t).isHermitian_ham _
  have hx : (coolingState t).m.IsHermitian := (coolingState t).M.H
  have he : Tendsto (fun β => gibbs (H β) β) atTop (𝓝 (coolingState t).m) :=
    cooling_limit t w hw
  refine ⟨leading_pos hh hx he, ?_⟩
  have hn : 0 ≤ hx.eigenvalues₀ secondLevel := by
    apply ge_of_tendsto (occupations hx he secondLevel)
    filter_upwards [eventually_gt_atTop 0] with β hb
    rw [gibbs_ordered (hh β) hb]
    exact (mul_pos (inv_pos.mpr (partitionFn_pos (hh β) β)) (Real.exp_pos _)).le
  apply lt_of_le_of_ne hn
  intro hz
  obtain ⟨C, _, hc⟩ := first_bound
  have hu := scaled_escape hh hx he secondLevel hz.symm
  obtain ⟨β, hb, hl⟩ := ((eventually_gt_atTop 0).and
    (hu.eventually (eventually_gt_atTop C))).exists
  exact hl.not_ge (hc t β _ hb (hw β hb))

theorem rank_lower (t : ℝ) : 2 ≤ (coolingState t).m.rank := by
  have hx : (coolingState t).m.IsHermitian := (coolingState t).M.H
  rw [hx.rank_eq_card_non_zero_eigs]
  let e : Idx ≃ Config := Fintype.equivOfCardEq (Fintype.card_fin _)
  have he (i : Idx) : hx.eigenvalues (e i) = probability t i := by
    change hx.eigenvalues₀ (e.symm (e i)) = _
    rw [e.symm_apply_apply]
    rfl
  let a : {i // hx.eigenvalues i ≠ 0} := ⟨e 0, by rw [he]; exact (first_two t).1.ne'⟩
  let b : {i // hx.eigenvalues i ≠ 0} :=
    ⟨e secondLevel, by rw [he]; exact (first_two t).2.ne'⟩
  have hn : a ≠ b := fun h =>
    (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val (e.injective (congrArg Subtype.val h)))
  exact Fintype.one_lt_card_iff_nontrivial.mpr ⟨a, b, hn⟩

/-- Both extreme spacings have the same finite coefficient as temperature tends to zero. -/
theorem edge_limits (t : ℝ) (w : ℝ → Source → ℝ)
    (hw : ∀ β : ℝ, 0 < β → Matches (gibbs ((fixedScope t).ham (w β)) β)) :
    let E := fun β => energy ((fixedScope t).isHermitian_ham (w β))
    let c := Real.log (probability t 0 / probability t secondLevel)
    (∀ β, E β secondLevel - E β 0 = E β (Fin.rev 0) - E β secondLevel.rev) ∧
    Tendsto (fun β => β * (E β secondLevel - E β 0)) atTop (𝓝 c) ∧
    Tendsto (fun β => β * (E β (Fin.rev 0) - E β secondLevel.rev)) atTop (𝓝 c) := by
  intro E c
  have hr (β : ℝ) : E β secondLevel - E β 0 = E β (Fin.rev 0) - E β secondLevel.rev :=
    (reference_quadratic (hopping_hermitian t) (hop_quadratic.smul_real t) (w β)).mirror_spacing
      ((fixedScope t).isHermitian_ham (w β)) 0 secondLevel
  have hu : Tendsto (fun β => β * (E β secondLevel - E β 0)) atTop (𝓝 c) :=
    scaled_limit (fun β => (fixedScope t).isHermitian_ham (w β)) (coolingState t).M.H
      (cooling_limit t w hw) secondLevel (first_two t).2
  exact ⟨hr, hu, hu.congr (fun β => by rw [hr])⟩

end
end DFT.Lattice.Bridge.PairedSites
