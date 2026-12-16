/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Exchange.Holes
import QM.ManyBody.Lattice.Exchange.Sector

/-!
# Bipartite hopping and reflection of the Hubbard spectrum

The two minus signs from opposite sublattice colours and fermionic
reordering cancel. The doublon number increases by M minus N.

## Main results

* `flip_kinetic` proves invariance of the hopping.
* `flip_doublons` evaluates the exact shift in interaction.
* `flip_number` sends the total count to its complement.
-/

namespace QM.ManyBody.Exchange

noncomputable section
open Matrix Finset
open scoped InnerProductSpace

variable {M : ℕ}

variable {A : Finset (Fin M)} {t : Bonds M}

lemma flip_move {i j : Fin (M + M)} (h : i ≠ j) (hc : colour A i * colour A j = -1) :
    flip A * (cre i * ann j) * (flip A)ᴴ = cre j * ann i := by
  rw [flip_prod,flip_cre,flip_ann,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hc,
    ann_mul_cre_eq,ite_eq_right h]
  simp

lemma flip_transfer {i j : Fin M} (h : i ∈ A ↔ j ∉ A) :
    flip A * transfer i j * (flip A)ᴴ = transfer j i := by
  have hn : i ≠ j := by rintro rfl; tauto
  have hc : sublatticeSign A i * sublatticeSign A j = -1 := by
    by_cases hj : j ∈ A <;> simp [sublatticeSign,h,hj]
  rw [transfer,mul_add,add_mul,flip_move (upM_injective.ne hn) (by rwa [colour_up,colour_up]),
    flip_move (dnM_injective.ne hn) (by rwa [colour_dn,colour_dn]),transfer]

theorem flip_kinetic (ht : t.IsSymm) (ha : Crosses t A) :
    flip A * kinetic t * (flip A)ᴴ = kinetic t := by
  simp only [kinetic,Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  have hs : t j i = t i j := congrFun (congrFun ht.eq i) j
  rw [hs]
  by_cases hn : t i j = 0
  · simp [hn]
  · rw [flip_transfer (ha i j hn)]

theorem flip_doublons (A : Finset (Fin M)) :
    flip A * doublons * (flip A)ᴴ = doublons + ((M : ℂ) • 1 - numTot) := by
  have he (i : Fin M) : flip A * (num (upM i)*num (dnM i)) * (flip A)ᴴ =
      num (upM i)*num (dnM i) + (1-charge i) := by
    rw [flip_prod,flip_num,flip_num,charge]
    noncomm_ring
  simp only [doublons,Finset.mul_sum,Finset.sum_mul,he,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Nat.cast_smul_eq_nsmul,total]

theorem flip_number (A : Finset (Fin M)) :
    flip A * numTot * (flip A)ᴴ = ((M : ℂ)+(M : ℂ)) • 1 - numTot := by
  simp only [total,Finset.mul_sum,Finset.sum_mul,flip_charge,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    add_smul,Nat.cast_smul_eq_nsmul]

theorem flip_hubbard (ht : t.IsSymm) (ha : Crosses t A) (U : ℝ) :
    flip A * hubbardHam t (fun _ => U) * (flip A)ᴴ =
      hubbardHam t (fun _ => U) + (U : ℂ) • ((M : ℂ) • (1 : Op M) - numTot) := by
  rw [split,mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,
    flip_kinetic ht ha,flip_doublons,smul_add,add_assoc]

end

end QM.ManyBody.Exchange
