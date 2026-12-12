/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Order.Factor

/-!
# Projecting a configuration onto separated sets of bonds

## Main results

* Closed walls project to closed walls on either side of a separation.
-/

namespace QM.ManyBody.XXZ.Order
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
noncomputable section

open QM.ManyBody.Ising
open scoped symmDiff

variable {N : ℕ} {s t : Finset Edge}


def wall (a : Basis N) := walls a.val

def Close (e f : Edge) : Prop :=
  e.2.1 ≤ f.2.1 + 2 ∧ f.2.1 ≤ e.2.1 + 2 ∧
  e.2.2 ≤ f.2.2 + 2 ∧ f.2.2 ≤ e.2.2 + 2

def Apart (s t : Finset Edge) := ∀ e ∈ s, ∀ f ∈ t, ¬ Close e f

lemma Apart.symm (h : Apart s t) : Apart t s := by
  intro e he f hf hh
  exact h f hf e he ⟨hh.2.1,hh.1,hh.2.2.2,hh.2.2.1⟩

lemma Apart.mono {a b : Finset Edge} (h : Apart s t) (ha : a ⊆ s) (hb : b ⊆ t) :
    Apart a b := fun e he f hf => h e (ha he) f (hb hf)

lemma Apart.disj (h : Apart s t) : Disjoint s t :=
  disjoint_left.mpr fun e he hf => h e he e hf (by unfold Close; omega)

lemma near_close {e f : Edge} (h : f ∈ near e) : Close e f := by
  rcases e with ⟨a,x,y⟩
  rcases f with ⟨b,i,j⟩
  cases a <;> cases b <;> simp [near,mem_shell,across,Close] at * <;> omega

private lemma joint {e f : Edge} {v : Point}
    (h : e.2 = v ∨ tip e = v) (k : f.2 = v ∨ tip f = v) : Close e f := by
  rcases e with ⟨a,x,y⟩
  rcases f with ⟨b,i,j⟩
  rcases v with ⟨r,z⟩
  cases a <;> cases b <;> simp [tip,Close] at * <;> omega

lemma closed_left (ha : Apart s t) (hc : Closed (s ∪ t)) : Closed s := by
  classical
  intro f
  let P (v : Point) := ∃ e ∈ s, e.2 = v ∨ tip e = v
  let g (v : Point) := if P v then f v else 0
  have hs : ∑ e ∈ s, δ g e = ∑ e ∈ s, δ f e := by
    refine sum_congr rfl fun e he => ?_
    have h₁ : P e.2 := ⟨e,he,.inl rfl⟩
    have h₂ : P (tip e) := ⟨e,he,.inr rfl⟩
    simp [δ,g,h₁,h₂]
  have ht : ∑ e ∈ t, δ g e = 0 := by
    refine sum_eq_zero fun e he => ?_
    have h₁ : ¬ P e.2 := by
      rintro ⟨d,hd,h⟩
      exact ha d hd e he (joint h (.inl rfl))
    have h₂ : ¬ P (tip e) := by
      rintro ⟨d,hd,h⟩
      exact ha d hd e he (joint h (.inr rfl))
    simp [δ,g,h₁,h₂]
  simpa only [sum_union ha.disj,hs,ht,add_zero] using hc g

lemma project_closed {a : Finset Edge} (ha : Apart s t) (hc : Closed a) (hu : a ⊆ s ∪ t) :
    Closed (a ∩ s) := by
  apply closed_left (ha.mono (show a ∩ s ⊆ s from inter_subset_right)
    (show a ∩ t ⊆ t from inter_subset_right))
  rwa [← inter_union_distrib_left,inter_eq_left.mpr hu]

abbrev Slice (N : ℕ) (s : Finset Edge) := ↥(states (wall (N := N)) 0 s)

lemma slice_sub (a : Slice N s) : wall a.val ⊆ s := (mem_filter.mp a.property).2.2

lemma wall_inj : Function.Injective (wall (N := N)) := by
  intro a b h
  exact Subtype.ext ((inside_walls (mem_powerset.mp a.property)).symm.trans
    ((congrArg (inside N) h).trans (inside_walls (mem_powerset.mp b.property))))

def project (a : Slice N (s ∪ t)) (ha : Apart s t) : Slice N s :=
  let v := wall a.val ∩ s
  let x : Basis N := ⟨inside N v,mem_powerset.mpr (filter_subset _ _)⟩
  have hx : wall x = v := walls_inside (project_closed ha (walls_closed _) (slice_sub a))
    (inter_subset_left.trans (walls_subset (mem_powerset.mp a.val.property)))
  ⟨x,mem_filter.mpr ⟨mem_univ _,Nat.zero_le _,hx ▸ inter_subset_right⟩⟩

lemma projected (a : Slice N (s ∪ t)) (ha : Apart s t) :
    wall (project a ha).val = wall a.val ∩ s :=
  walls_inside (project_closed ha (walls_closed _) (slice_sub a))
    (inter_subset_left.trans (walls_subset (mem_powerset.mp a.val.property)))

lemma wall_join (ha : Apart s t) (a : Slice N s) (b : Slice N t) :
    wall (flip b.val a.val) = wall a.val ∪ wall b.val := by
  change walls (a.val.val ∆ b.val.val) = _
  rw [walls_flip]
  have hd := (ha.mono (slice_sub a) (slice_sub b)).disj
  change wall a.val ∆ wall b.val = _
  ext e
  rw [mem_symmDiff,mem_union]
  have : e ∈ wall a.val → e ∉ wall b.val := fun h => disjoint_left.mp hd h
  tauto

def join (ha : Apart s t) (a : Slice N s) (b : Slice N t) : Slice N (s ∪ t) :=
  ⟨flip b.val a.val,mem_filter.mpr ⟨mem_univ _,Nat.zero_le _,by
    rw [wall_join ha a b]; exact union_subset_union (slice_sub a) (slice_sub b)⟩⟩

lemma intersect_join (ha : Apart s t) (a : Slice N s) (b : Slice N t) :
    (wall a.val ∪ wall b.val) ∩ s = wall a.val := by
  have hd := (ha.symm.mono (slice_sub b) (Subset.refl s)).disj
  rw [union_inter_distrib_right,inter_eq_left.mpr (slice_sub a),disjoint_iff_inter_eq_empty.mp hd,
    union_empty]

end
end QM.ManyBody.XXZ.Order
