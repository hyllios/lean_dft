/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Order.Tour
import QM.ManyBody.Lattice.Order.Rates
import QM.ManyBody.Lattice.Order.Split

/-!
# Peierls inequality for exact imaginary-time supports

## Main results

* Removing a separated component of the union of visited walls cancels the exterior partition sum.
-/

namespace QM.ManyBody.XXZ.Order
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
noncomputable section

open QM.ManyBody.Ising
open scoped symmDiff

variable {N : ℕ} {s t : Finset Edge}


variable {β Δ : ℝ}

lemma Around.nonempty {p : Point} (h : Around p s) : s.Nonempty := by
  obtain ⟨v,hv,_,hh⟩ := h
  have he := mt (spin_zero (s := v) (p := p)) hh
  push Not at he
  obtain ⟨e,he,_⟩ := he
  exact ⟨e,hv he⟩

lemma Around.split {p : Point} (h : Around p (s ∪ t)) (ha : Apart s t) :
    Around p s ∨ Around p t := by
  obtain ⟨v,hv,hc,hh⟩ := h
  have hs := project_closed ha hc hv
  have ht := project_closed ha.symm hc (hv.trans (union_comm s t).subset)
  by_cases he : spin (v ∩ s) p = 0
  · right
    refine ⟨_,inter_subset_right,ht,?_⟩
    have hu : v ∩ s ∪ v ∩ t = v := by rw [← inter_union_distrib_left,inter_eq_left.mpr hv]
    have hsum : spin v p = spin (v ∩ s) p + spin (v ∩ t) p := by
      unfold spin
      rw [← sum_union (ha.mono (show v ∩ s ⊆ s from inter_subset_right)
        (show v ∩ t ⊆ t from inter_subset_right)).disj,hu]
    rwa [hsum,he,zero_add] at hh
  · exact .inl ⟨_,inter_subset_right,hs,he⟩

lemma extract_component {p : Point} (h : Around p s) :
    ∃ a b, s = a ∪ b ∧ Linked a ∧ Around p a ∧ Apart a b := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hl : Linked s
    · exact ⟨s,∅,(union_empty s).symm,hl,h,by simp [Apart]⟩
    unfold Linked at hl
    push Not at hl
    obtain ⟨u,hu,hne,hne',ha⟩ := hl
    let v := s \ u
    have hs : s = u ∪ v := (union_sdiff_of_subset hu).symm
    have hv : v ⊂ s := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,fun hx => ?_⟩
      obtain ⟨e,he⟩ := hne
      exact (mem_sdiff.mp (show e ∈ v by rw [hx]; exact hu he)).2 he
    have he : ∀ a b, s = a ∪ b → a ⊂ s → Apart a b → Around p a →
        ∃ x y, s = x ∪ y ∧ Linked x ∧ Around p x ∧ Apart x y := by
      intro a b hab hlt hd hh
      obtain ⟨x,y,rfl,hx,hp,hxy⟩ := ih a hlt hh
      refine ⟨x,y ∪ b,hab.trans (union_assoc _ _ _),hx,hp,?_⟩
      intro e he f hf
      rcases mem_union.mp hf with hf|hf
      · exact hxy e he f hf
      · exact hd e (mem_union_left _ he) f hf
    have hh : Around p (u ∪ v) := hs ▸ h
    rcases hh.split ha with hh|hh
    · exact he u v hs (Finset.ssubset_iff_subset_ne.mpr ⟨hu,hne'⟩) ha hh
    · exact he v u (hs.trans (union_comm u v)) hv (Apart.symm ha) hh

def domain (N : ℕ) := frame (box N)
def clusters (N : ℕ) (p : Point) : Finset (Finset Edge) := by
  classical
  exact ((domain N).powerset.filter (fun u => Linked u ∧ Around p u) : Finset (Finset Edge))

lemma full_entry (N : ℕ) (β Δ : ℝ) (i : Basis N) :
    diagHeat wall (generator N β Δ) 0 (domain N) i = exp (generator N β Δ) i i := by
  let M := generator N β Δ
  have ha (x : Basis N) : allow wall 0 (domain N) x = 1 := by
    have hh : wall x ⊆ domain N := walls_subset (mem_powerset.mp x.property)
    simp [allow,gate,hh]
  have hk : kernel wall M 0 (domain N) = M := by ext; simp [kernel,ha]
  have hh := path_series wall M M 0 (domain N) i 0 (by intros; simp)
  simp only [path,ha,hk,Real.exp_zero,one_mul,mul_one] at hh
  exact hh.unique (exp_entry M i i)

lemma gas_total (N : ℕ) (β Δ : ℝ) :
    ∑ s ∈ (domain N).powerset, activity N β Δ s = Z N β Δ := by
  unfold activity
  rw [recover]
  simp only [gas,part,full_entry,Z,trace,diag_apply]

lemma active_pos (N : ℕ) (hb : 0 < β) (hd : 0 < Δ) (s : Finset Edge) :
    0 ≤ activity N β Δ s := by
  unfold activity gas part
  rw [coef_sum]
  exact sum_nonneg fun i _ => heat_pos hb hd i s

open scoped Classical in
lemma erase_component (N : ℕ) (p : Point) (hb : 0 < β) (hd : 0 < Δ) :
    (∑ s ∈ (domain N).powerset.filter (Around p), activity N β Δ s) ≤
      (∑ a ∈ clusters N p, activity N β Δ a) * Z N β Δ := by
  let W := activity N β Δ
  let B (a : Finset Edge) := (domain N).powerset.filter (Apart a)
  let F (a : Finset Edge) := (B a).image (fun b => a ∪ b)
  have he : (domain N).powerset.filter (Around p) ⊆ (clusters N p).biUnion F := by
    intro s hs
    obtain ⟨h,hp⟩ := mem_filter.mp hs
    obtain ⟨a,b,rfl,hl,hh,ha⟩ := extract_component hp
    have hu := mem_powerset.mp h
    exact mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨mem_powerset.mpr (subset_union_left.trans hu),hl,hh⟩,
      mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_powerset.mpr (subset_union_right.trans hu),ha⟩,rfl⟩⟩
  have hw := active_pos N hb hd
  refine (sum_le_sum_of_subset_of_nonneg he (fun s _ _ => hw s)).trans
    ((sum_biUnion_le_of_nonneg hw _ F).trans ?_)
  rw [Finset.sum_mul]
  refine sum_le_sum fun a _ => ?_
  refine (sum_image_le_of_nonneg (fun s _ => hw s)).trans ?_
  refine le_trans (b := ∑ b ∈ B a, W a * W b) ?_ ?_
  · exact sum_le_sum fun b hb' => (activity_mul N β Δ (mem_filter.mp hb').2).le
  rw [← Finset.mul_sum,← gas_total N β Δ]
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun s _ _ => hw s)) (hw a)

open scoped Classical in
theorem history_peierls (N : ℕ) (p : Point) (hb : 0 < β) (hd : 0 < Δ) :
    1/2 - pinnedMoment N p β Δ ≤ ∑ a ∈ clusters N p, activity N β Δ a := by
  unfold pinnedMoment
  rw [sub_sub_cancel]
  apply (div_le_iff₀ (Z_pos N β Δ)).mpr
  refine le_trans ?_ (erase_component N p hb hd)
  let W (i : Basis N) (s : Finset Edge) :=
    coef (fun u => diagHeat wall (generator N β Δ) 0 u i) s
  rw [← sum_subtype_of_mem (s := bad N p) (p := (· ∈ configs N)) _
    (fun x hx => (mem_filter.mp hx).1)]
  unfold activity gas part
  simp only [coef_sum]
  rw [sum_comm (s := (domain N).powerset.filter (Around p))]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (subset_univ ((bad N p).subtype (· ∈ configs N)))
    (fun i _ _ => sum_nonneg fun s _ => heat_pos hb hd i s))
  refine sum_le_sum fun i hi => ?_
  have hp := (mem_filter.mp (mem_subtype.mp hi)).2
  have he : spin (wall i) p ≠ 0 := by
    simp [wall,spin_walls (mem_powerset.mp i.property),bit,hp]
  have hh (s : Finset Edge) (hs : ¬ Around p s) : W i s = 0 := by
    apply coef_gate_self (wall i)
    · intro u hu
      simp [diagHeat,states,hu]
    · exact fun h => hs ⟨_,h,walls_closed _,he⟩
  have hu : ∑ s ∈ (domain N).powerset.filter (Around p), W i s =
      ∑ s ∈ (domain N).powerset, W i s :=
    sum_subset (filter_subset _ _) fun s h hn => hh s (fun h' => hn (mem_filter.mpr ⟨h,h'⟩))
  change gibbsWeight _ _ _ i.val ≤ ∑ s ∈ _, W i s
  rw [hu]
  unfold W
  rw [recover,full_entry]
  simp [gibbsWeight]

end
end QM.ManyBody.XXZ.Order
