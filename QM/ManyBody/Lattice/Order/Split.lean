/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Order.Bonds

/-!
# Spatial factorization of pinned XXZ histories

## Main results

* The restricted generator splits as a tensor sum across separated bond sets.
-/

namespace QM.ManyBody.XXZ.Order
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
noncomputable section

open QM.ManyBody.Ising
open scoped symmDiff

variable {N : ℕ} {s t : Finset Edge}


set_option maxHeartbeats 800000 in -- heartbeats: nested finite subtypes in the inverse maps
def pairEquiv (N : ℕ) (ha : Apart s t) : Slice N s × Slice N t ≃ Slice N (s ∪ t) :=
  Equiv.ofBijective (fun x : Slice N s × Slice N t => join ha x.1 x.2) (by
    constructor
    · rintro ⟨a,b⟩ ⟨c,d⟩ h
      have hh := congrArg (fun z : Slice N (s ∪ t) => wall z.val) h
      change wall (flip b.val a.val) = wall (flip d.val c.val) at hh
      rw [wall_join ha a b,wall_join ha c d] at hh
      change (a,b) = (c,d)
      rw [Prod.mk.injEq]
      constructor
      · apply Subtype.ext; apply wall_inj
        exact (intersect_join ha a b).symm.trans
          ((congrArg (· ∩ s) hh).trans (intersect_join ha c d))
      · apply Subtype.ext; apply wall_inj
        rw [union_comm,union_comm (wall c.val)] at hh
        exact (intersect_join ha.symm b a).symm.trans
          ((congrArg (· ∩ t) hh).trans (intersect_join ha.symm d c))
    · intro a
      let b : Slice N (t ∪ s) := ⟨a.val,by rw [union_comm]; exact a.property⟩
      refine ⟨(project a ha,project b ha.symm),Subtype.ext (wall_inj ?_)⟩
      change wall (flip (project b ha.symm).val (project a ha).val) = wall a.val
      rw [wall_join ha (project a ha) (project b ha.symm),projected,projected]
      change wall a.val ∩ s ∪ wall a.val ∩ t = _
      rw [← inter_union_distrib_left,inter_eq_left.mpr (slice_sub a)])

lemma flip_comm (a b : Basis N) : flip b a = flip a b :=
  Subtype.ext (symmDiff_comm _ _)

lemma split_hop (ha : Apart s t) (a c : Slice N s) (b d : Slice N t) :
    (∑ e ∈ wall a.val, if exchange e (flip b.val a.val).val =
        (flip d.val c.val).val then (1 : ℝ) else 0) =
      if b = d then hopping N a.val c.val else 0 := by
  by_cases h : b = d
  · subst d
    rw [ite_eq_left rfl]
    refine sum_congr rfl fun e he => ?_
    have hn : e ∉ wall b.val := disjoint_left.mp (ha.mono (slice_sub a) (slice_sub b)).disj he
    rw [flip_exchange _ _ _ hn]
    have hh : exchange e a.val.val ∆ b.val.val = (flip b.val c.val).val ↔
        exchange e a.val.val = c.val.val := by
      change _ = c.val.val ∆ b.val.val ↔ _
      constructor
      · intro hh
        simpa using congrArg (fun z => z ∆ b.val.val) hh
      · intro hh; rw [hh]
    simp only [hh]
  rw [ite_eq_right h]
  refine sum_eq_zero fun e he => ite_eq_right fun hx => h ?_
  apply Subtype.ext
  apply wall_inj
  rw [← intersect_join ha.symm b a,← intersect_join ha.symm d c,union_comm,
    union_comm (wall d.val),← wall_join ha a b,← wall_join ha c d]
  ext f
  simp only [mem_inter,wall,← hx]
  by_cases hf : f ∈ t
  · rw [untouched _ _ _ (fun h' => ha e (slice_sub a he) f hf (near_close h'))]
  · simp [hf]

def gas (N : ℕ) (β Δ : ℝ) := part (wall (N := N)) (generator N β Δ) 0

lemma gas_mul (N : ℕ) (β Δ : ℝ) (ha : Apart s t) :
    gas N β Δ (s ∪ t) = gas N β Δ s * gas N β Δ t := by
  unfold gas
  rw [part_eq,part_eq,part_eq]
  refine tensor_trace _ _ _ (pairEquiv N ha) ?_
  rintro ⟨a,b⟩ ⟨c,d⟩
  let M := generator N β Δ
  change M (flip b.val a.val) (flip d.val c.val) =
    (if b = d then M a.val c.val else 0) + (if a = c then M b.val d.val else 0)
  have he : flip b.val a.val = flip d.val c.val ↔ a = c ∧ b = d := by
    constructor
    · intro h
      exact Prod.mk.inj ((pairEquiv N ha).injective (a₁ := (a,b)) (a₂ := (c,d)) (Subtype.ext h))
    · rintro ⟨rfl,rfl⟩; rfl
  have hh : hopping N (flip b.val a.val) (flip d.val c.val) =
      (if b = d then hopping N a.val c.val else 0) +
      (if a = c then hopping N b.val d.val else 0) := by
    change (∑ e ∈ wall (flip b.val a.val), _) = _
    rw [wall_join ha a b,sum_union (ha.mono (slice_sub a) (slice_sub b)).disj,split_hop ha a c b d,
      flip_comm a.val b.val,flip_comm c.val d.val,split_hop ha.symm b d a c]
  have hw : (walls (flip b.val a.val).val).card =
      (walls a.val.val).card + (walls b.val.val).card := by
    change (wall _).card = _
    rw [wall_join ha a b,card_union_of_disjoint (ha.mono (slice_sub a) (slice_sub b)).disj]
    rfl
  simp only [M,gen_entry,hh,hw,he,Nat.cast_add,Subtype.val_inj]
  split_ifs <;> first | tauto | ring

def activity (N : ℕ) (β Δ : ℝ) := coef (gas N β Δ)

lemma activity_mul (N : ℕ) (β Δ : ℝ) (ha : Apart s t) :
    activity N β Δ (s ∪ t) = activity N β Δ s * activity N β Δ t :=
  product_coef _ _ _ ha.disj fun _ h _ k => gas_mul _ _ _ (ha.mono h k)

end
end QM.ManyBody.XXZ.Order
