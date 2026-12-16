/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Collective.Symmetry

/-!
# Collective hard-core source spectrum

The site flip has local eigenvalues plus and minus one.
On a number column with k occupied bits the sum of these
signs is L minus twice k.

## Main results

* `all_levels` gives the full tensor-product eigenbasis.
* `source_spectrum` retains one column per number sector.
-/

namespace DFT.Lattice.Bridge.Collective

noncomputable section
open Matrix QM.ManyBody Finset HardCore

variable {L : ℕ}

def flip (i : Fin L) := lower i + (lower i)ᴴ
def source (L : ℕ) := ∑ i : Fin L, flip i
def level (L : ℕ) (k : ℕ) : ℝ := L - 2*(k : ℝ)
def levels (L : ℕ) : Small L := diagonal fun k => (level L k.val : ℂ)

lemma flip_single (i : Fin L) (s : Config L) :
    flip i *ᵥ Pi.single s 1 =
      Pi.single (if i ∈ s then s.erase i else insert i s) 1 := by
  rw [flip,add_mulVec,lower_single,raise_single]
  by_cases h : i ∈ s <;> simp [h]

private lemma insertion (i : Fin L) (s t : Config L) (hi : i ∉ s) :
    rotate L (insert i s) t = (if i ∈ t then -1 else 1 : ℂ) * rotate L s t := by
  have he : (∏ j ∈ univ.erase i, H (bits L (insert i s) j) (bits L t j)) =
      ∏ j ∈ univ.erase i, H (bits L s j) (bits L t j) := by
    refine prod_congr rfl fun j hj => ?_
    simp [bit,(mem_erase.mp hj).1]
  simp only [rotate,tensor,Matrix.of_apply]
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _
    (fun j => H (bits L s j) (bits L t j)) (mem_univ i),he,← mul_assoc]
  by_cases h : i ∈ t <;> simp [bit,h,hi,H]

lemma flip_action (i : Fin L) (s t : Config L) :
    (flip i * rotate L) s t = (if i ∈ t then -1 else 1 : ℂ) * rotate L s t := by
  have hf : (flip i)ᴴ = flip i := by simp [flip,add_comm]
  let r := if i ∈ s then s.erase i else insert i s
  have he : (flip i * rotate L) s t = rotate L r t := by
    have hc := flip_single i s
    have h (u : Config L) : flip i s u = if u = r then 1 else 0 := by
      have hh := congrFun hc u
      rw [mulVec_single_one,Pi.single_apply] at hh
      change flip i u s = if u = r then 1 else 0 at hh
      rw [← hf,conjTranspose_apply,hh]
      split <;> simp
    simp [Matrix.mul_apply,h]
  rw [he]
  by_cases hi : i ∈ s
  · have hh := insertion i (s.erase i) t (notMem_erase i s)
    rw [insert_erase hi] at hh
    simp only [r,hi,ite_true]
    rw [hh]
    split <;> simp
  simpa [r,hi] using insertion i s t hi

theorem all_levels (L : ℕ) :
    source L * rotate L = rotate L * diagonal (fun s => (level L s.card : ℂ)) := by
  ext s t
  rw [source,Matrix.sum_mul,Matrix.sum_apply,Matrix.mul_diagonal,mul_comm]
  simp_rw [flip_action]
  rw [← sum_mul]
  congr 1
  have he (i : Fin L) : (if i ∈ t then -1 else 1 : ℂ) = 1 - if i ∈ t then 2 else 0 := by
    split <;> norm_num
  simp_rw [he,sum_sub_distrib,← sum_filter]
  simp [level,mul_comm]

theorem source_spectrum (L : ℕ) :
    source L * (dicke L * small L) = (dicke L * small L) * levels L := by
  rw [intertwine,← Matrix.mul_assoc,all_levels,Matrix.mul_assoc,Matrix.mul_assoc]
  congr 1
  ext s k
  rw [levels,diagonal_mul,mul_diagonal]
  by_cases h : s.card = k.val <;> simp [dicke,h,mul_comm]

end

end DFT.Lattice.Bridge.Collective
