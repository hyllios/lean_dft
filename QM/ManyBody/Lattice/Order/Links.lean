/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Order.Pauli

/-!
# Internal XXZ bonds

## Main results

* Oriented nearest-neighbor pairs count each internal broken bond once.
* The hopping operator has no contribution across the free boundary.
-/
namespace QM.ManyBody.XXZ.Half
open QM.ManyBody.Ising QM.ManyBody.MerminWagner Matrix Finset
open scoped symmDiff
noncomputable section

variable {N : ℕ}

def edge (x y : Vertex N) : Edge := (decide (x.val.1 ≠ y.val.1), x.val)
def J (x y : Vertex N) : ℝ := if across (edge x y) = y.val then 1 else 0
def links (N : ℕ) := (univ : Finset (Vertex N × Vertex N)).filter
  fun p => across (edge p.1 p.2) = p.2.val

lemma nearby (N : ℕ) : Local (fun x : Vertex N => x.val) J 1 1 := by
  refine ⟨Subtype.val_injective, fun x y => ?_, fun x y h => ?_⟩
  · unfold J; split <;> simp
  · have he : across (edge x y) = y.val := by simpa [J] using h
    rw [← he]
    unfold edge
    cases decide (x.val.1 ≠ y.val.1) <;> simp [across, radius]

lemma diff (e : Edge) : e.2 ≠ across e := by
  rcases e with ⟨_|_, x, y⟩ <;> simp [across] <;> omega

lemma internal (a : Basis N) (e : Edge) (he : e ∈ walls a.val) :
    e ∉ walls (Ising.box N) ↔ e.2 ∈ Ising.box N ∧ across e ∈ Ising.box N := by
  rw [in_wall] at he
  rw [in_wall]
  have h := mem_powerset.mp a.property
  have h₁ : e.2 ∈ a.val → e.2 ∈ Ising.box N := fun hx => h hx
  have h₂ : across e ∈ a.val → across e ∈ Ising.box N := fun hx => h hx
  tauto

lemma exchanged (e : Edge) (a : Basis N) (z : Point) :
    z ∈ exchange e a.val ↔ Equiv.swap e.2 (across e) z ∈ a.val := by
  constructor
  · intro h
    obtain ⟨y, hy, rfl⟩ := mem_image.mp h
    simpa using hy
  · intro h
    exact mem_image.mpr ⟨_, h, by simp⟩

lemma hop_internal (a b : Basis N) :
    hopping N a b = ∑ e ∈ walls a.val \ walls (Ising.box N),
      if exchange e a.val = b.val then (1 : ℝ) else 0 := by
  symm
  apply sum_subset sdiff_subset
  intro e he hn
  apply ite_eq_right
  intro h
  have hb := mem_powerset.mp b.property
  rw [← h] at hb
  apply hn
  refine mem_sdiff.mpr ⟨he, (internal a e he).mpr ?_⟩
  have ha := mem_powerset.mp a.property
  rw [in_wall] at he
  by_cases hx : e.2 ∈ a.val
  · exact ⟨ha hx, hb ((exchanged e a _).mpr (by simpa using hx))⟩
  have hy : across e ∈ a.val := by tauto
  exact ⟨hb ((exchanged e a _).mpr (by simpa using hy)), ha hy⟩

lemma swap_toggle {x y : Vertex N} (a : Basis N) (he : across (edge x y) = y.val)
    (hw : ¬ (x.val ∈ a.val ↔ y.val ∈ a.val)) :
    exchange (edge x y) a.val = (toggle y (toggle x a)).val := by
  have hn : x.val ≠ y.val := he ▸ diff (edge x y)
  ext z
  rw [exchanged, he]
  change Equiv.swap x.val y.val z ∈ a.val ↔ z ∈ a.val ∆ {x.val} ∆ {y.val}
  by_cases h : z = x.val
  · subst z; simp [mem_symmDiff, hn]; tauto
  by_cases k : z = y.val
  · subst z; simp [mem_symmDiff, hn.symm]; tauto
  simp [Equiv.swap_apply_of_ne_of_ne h k, mem_symmDiff, h, k]

lemma link_sum (a : Basis N) (f : Edge → ℂ) :
    (∑ p ∈ links N, if ¬ (p.1.val ∈ a.val ↔ p.2.val ∈ a.val)
      then f (edge p.1 p.2) else 0) = ∑ e ∈ walls a.val \ walls (Ising.box N), f e := by
  rw [← sum_filter]
  apply sum_bij (fun p _ => edge p.1 p.2)
  · rintro ⟨x, y⟩ hp
    obtain ⟨hl, hw⟩ := mem_filter.mp hp
    have he : across (edge x y) = y.val := (mem_filter.mp hl).2
    rw [mem_sdiff, in_wall, in_wall, he]
    exact ⟨hw, not_not.mpr (iff_of_true x.property y.property)⟩
  · rintro ⟨x, y⟩ hp ⟨u, v⟩ hq h
    have hy : across (edge x y) = y.val := (mem_filter.mp (mem_filter.mp hp).1).2
    have hv : across (edge u v) = v.val := (mem_filter.mp (mem_filter.mp hq).1).2
    exact Prod.ext (Subtype.ext (congrArg Prod.snd h))
      (Subtype.ext (hy.symm.trans ((congrArg across h).trans hv)))
  · intro e he
    obtain ⟨hw, hn⟩ := mem_sdiff.mp he
    obtain ⟨hx, hy⟩ := (internal a e hw).mp hn
    let x : Vertex N := ⟨e.2, hx⟩
    let y : Vertex N := ⟨across e, hy⟩
    have heq : edge x y = e := by
      change (decide (e.2.1 ≠ (across e).1), e.2) = e
      rcases e with ⟨_|_, i, j⟩ <;> simp [across, show i ≠ i - 1 by omega]
    refine ⟨(x, y), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, (in_wall _ _).mp hw⟩, heq⟩
    change across (edge x y) = across e
    rw [heq]
  · intro p _; rfl

end
end QM.ManyBody.XXZ.Half
