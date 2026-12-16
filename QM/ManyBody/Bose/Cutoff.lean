/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.ManyBody.Bose.PairedForm

/-!
# Energy minima of diagonal bosonic pair forms

## Main results

* `cutoff_minimum` constructs a minimizer for any finite set of active modes.
* `bounded_iff` characterizes a uniform lower bound over all cutoffs.
* `Vacuum.minimum` attains the full form minimum for summable energy shifts.
-/

noncomputable section

namespace QM.ManyBody.BoseMode.Squeezing

open Filter Topology Real
open scoped InnerProductSpace ComplexConjugate

variable {ι : Type} {t : ι → ℝ} {κ : ℝ}

open Classical in
def cut (t : ι → ℝ) (S : Finset ι) (i : ι) := if i ∈ S then t i else 0

lemma cut_vacuum (ht : ∀ i, 0 ≤ t i) (hu : ∀ i, t i ≤ κ)
    (hk : κ < 1) (S : Finset ι) : Vacuum (cut t S) (state (cut t S)) := by
  refine state_vacuum (κ := max κ 0) (fun i ↦ ?_) (fun i ↦ ?_)
    (max_lt hk zero_lt_one) (summable_of_ne_finset_zero (s := S) fun i hi ↦ ?_)
  · unfold cut
    split <;> simp [ht]
  · unfold cut
    split
    · exact (hu i).trans (le_max_left _ _)
    · exact le_max_right _ _
  · simp [cut, hi]

def CutoffEnergy (E Δ : ι → ℝ) (S : Finset ι) (ψ : Config ι → ℂ) (e : ℝ) : Prop :=
  UnitState ψ ∧ ∃ f : ι → ℝ, (∀ i ∈ S, ModeEnergy (E i) (Δ i) ψ i (f i)) ∧ ∑ i ∈ S, f i = e

def BareEnergy (E Δ : ι → ℝ) (ψ : Config ι → ℂ) (e : ℝ) : Prop :=
  UnitState ψ ∧ ∃ f : ι → ℝ, (∀ i, ModeEnergy (E i) (Δ i) ψ i (f i)) ∧ HasSum f e

variable {E Δ L : ι → ℝ} {ψ : Config ι → ℂ}
  (h : ∀ i, Square (E i) (Δ i) (t i) (L i))
  (ht : ∀ i, 0 ≤ t i) (hu : ∀ i, t i ≤ κ) (hk : κ < 1)

include h ht in
lemma cutoff_lower (S : Finset ι) {e : ℝ} (he : CutoffEnergy E Δ S ψ e) :
    -(∑ i ∈ S, L i) ≤ e := by
  obtain ⟨hψ,f,hf,rfl⟩ := he
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum fun i hi ↦ (h i).lower (ht i) hψ (hf i hi)

include h ht hu hk in
theorem cutoff_minimum (S : Finset ι) :
    CutoffEnergy E Δ S (state (cut t S)) (-(∑ i ∈ S, L i)) ∧
    IsLeast {e | ∃ φ, CutoffEnergy E Δ S φ e} (-(∑ i ∈ S, L i)) := by
  have hv := cut_vacuum ht hu hk S
  have hm : CutoffEnergy E Δ S (state (cut t S)) (-(∑ i ∈ S, L i)) := by
    refine ⟨hv.2, fun i ↦ -L i, fun i hi ↦ ?_, Finset.sum_neg_distrib _⟩
    have he : cut t S i = t i := by simp [cut, hi]
    exact Square.attain (he.symm ▸ h i) (he.symm ▸ ht i) hv
  exact ⟨hm, ⟨_,hm⟩, fun _ ⟨_,he⟩ ↦ cutoff_lower h ht S he⟩

include h ht hu hk in
theorem bounded_iff :
    (∃ b, ∀ S ψ e, CutoffEnergy E Δ S ψ e → b ≤ e) ↔ Summable L := by
  constructor
  · rintro ⟨b,hb⟩
    exact summable_of_sum_le (fun i ↦ (h i).nonneg) (c := -b)
      fun S ↦ le_neg.mpr (hb S _ _ (cutoff_minimum h ht hu hk S).1)
  · intro hs
    exact ⟨-(∑' i, L i), fun S _ _ he ↦
      (neg_le_neg (hs.sum_le_tsum S (fun i _ ↦ (h i).nonneg))).trans (cutoff_lower h ht S he)⟩

include h ht in
theorem Vacuum.minimum (hv : Vacuum t ψ) (hs : Summable L) :
    BareEnergy E Δ ψ (-(∑' i, L i)) ∧
    IsLeast {e | ∃ φ, BareEnergy E Δ φ e} (-(∑' i, L i)) := by
  have ha : BareEnergy E Δ ψ (-(∑' i, L i)) :=
    ⟨hv.2, _, fun i ↦ (h i).attain (ht i) hv, hs.hasSum.neg⟩
  refine ⟨ha, ⟨_,ha⟩, ?_⟩
  rintro e ⟨φ,hφ,f,hf,he⟩
  exact hasSum_le (fun i ↦ (h i).lower (ht i) hφ (hf i)) hs.hasSum.neg he


include h in
theorem loss_diverges (hs : ¬ Summable L) :
    Tendsto (fun S : Finset ι ↦ -(∑ i ∈ S, L i)) atTop atBot := by
  apply tendsto_neg_atTop_atBot.comp
  refine tendsto_atTop.2 fun b ↦ ?_
  have hex : ∃ S : Finset ι, b < ∑ i ∈ S, L i := by
    by_contra! hn
    exact hs (summable_of_sum_le (fun i ↦ (h i).nonneg) hn)
  obtain ⟨S, hS⟩ := hex
  filter_upwards [eventually_ge_atTop S] with R hR
  exact hS.le.trans (Finset.sum_le_sum_of_subset_of_nonneg hR fun i _ _ ↦ (h i).nonneg)

include h ht hu hk in
theorem bare_trial (S : Finset ι) :
    BareEnergy E Δ (state (cut t S)) (-(∑ i ∈ S, L i)) := by
  classical
  have hv := cut_vacuum ht hu hk S
  refine ⟨hv.2, fun i ↦ if i ∈ S then -L i else 0, fun i ↦ ?_, ?_⟩
  · by_cases hi : i ∈ S
    · simp only [ite_eq_left hi]
      have he : cut t S i = t i := by simp [cut, hi]
      exact Square.attain (he.symm ▸ h i) (he.symm ▸ ht i) hv
    · simp only [ite_eq_right hi]
      refine ⟨_, hasSum_zero, fun m ↦ ?_⟩
      obtain ⟨x, z, hx, ha⟩ := hv.1 i m.val m.property
      refine ⟨x, _, z, hx, ha, ?_⟩
      simp [form, cut, hi]
  · rw [← Finset.sum_neg_distrib]
    convert hasSum_sum_of_ne_finset_zero
      (f := fun i ↦ if i ∈ S then -L i else 0) (s := S) (fun i hi ↦ ite_eq_right hi) using 1
    · exact Finset.sum_congr rfl fun i hi ↦ (ite_eq_left hi).symm
    · infer_instance


include h ht hu hk in
theorem no_bare_minimum (hs : ¬ Summable L) :
    ¬ ∃ e, IsLeast {x | ∃ φ, BareEnergy E Δ φ x} e := by
  rintro ⟨e, he⟩
  have hb (S : Finset ι) : e ≤ -(∑ i ∈ S, L i) := he.2 ⟨_, bare_trial h ht hu hk S⟩
  exact hs (summable_of_sum_le (fun i ↦ (h i).nonneg) (c := -e)
    fun S ↦ le_neg.mpr (hb S))

end QM.ManyBody.BoseMode.Squeezing
