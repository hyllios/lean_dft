/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Order.Bonds
import QM.ManyBody.Lattice.Order.Estimate

/-!
# Exchange cost for the growth of a wall support

## Main results

* Exponential suppression in the minimum wall count and in the size of the visited region.
-/

namespace QM.ManyBody.XXZ.Order
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
noncomputable section

open QM.ManyBody.Ising
open scoped symmDiff

variable {N : ℕ} {s t : Finset Edge}


variable {β Δ : ℝ}

def rate (Δ : ℝ) := Real.log (1+Δ/2) / 7

lemma rate_pos (hd : 0 < Δ) : 0 < rate Δ :=
  div_pos (Real.log_pos (by linarith)) (by norm_num)

def jump (N m : ℕ) (β Δ : ℝ) : Matrix (Basis N) (Basis N) ℝ :=
  fun i j => if (wall i).card ≤ m then
    β/2 * hopping N i j + if i = j then tension β Δ * (m - ((wall i).card : ℝ)) else 0
    else 0

lemma shift_ok (N m : ℕ) (β Δ : ℝ) :
    Shifted wall (generator N β Δ) (jump N m β Δ) m (tension β Δ * m) := by
  intro i hi j
  rw [gen_entry]
  rw [jump,ite_eq_left hi]; unfold wall
  split <;> ring

lemma jump_pos (m : ℕ) (hb : 0 < β) (hd : 0 < Δ) (i j : Basis N) :
    0 ≤ jump N m β Δ i j := by
  unfold jump
  split
  · rename_i h
    exact add_nonneg (mul_nonneg (by positivity) (hop_nonneg _ _))
      (ite_nonneg (mul_nonneg (by unfold tension; positivity)
        (sub_nonneg.mpr (by exact_mod_cast h))) le_rfl)
  · exact le_rfl

lemma paid (hd : 0 < Δ) (i j : Basis N) :
    hopping N i j * feeExp wall (rate Δ) i j ≤ hopping N i j * (1+Δ/2) := by
  by_cases h : ∃ e, exchange e i.val = j.val
  · obtain ⟨e,he⟩ := h
    have hu : wall i ∪ wall j ⊆ wall i ∪ near e := by
      intro d h
      rcases mem_union.mp h with h|h
      · exact mem_union_left _ h
      by_cases hn : d ∈ near e
      · exact mem_union_right _ hn
      unfold wall at h
      rw [← he,untouched _ _ _ hn] at h
      exact mem_union_left _ h
    have hh := (card_le_card hu).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (near_card e) _))
    apply mul_le_mul_of_nonneg_left _ (hop_nonneg i j)
    unfold feeExp
    apply (Real.le_log_iff_exp_le (by positivity)).mp
    have hv : ((wall i ∪ wall j).card : ℝ) ≤ (wall i).card + 7 := by exact_mod_cast hh
    have hx := mul_le_mul_of_nonneg_left hv (rate_pos hd).le
    unfold rate at *
    linarith only [hx]
  · push Not at h
    simp [hopping,h]

def cap (m r : ℕ) (β Δ : ℝ) := tension β Δ * m - β*Δ/4*r

lemma cap_pos {m r : ℕ} (hm : r ≤ m) (hb : 0 < β) (hd : 0 < Δ) : 0 ≤ cap m r β Δ := by
  have he := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hm)
    (show 0 ≤ β*Δ by positivity)
  unfold cap tension
  linarith only [he,show 0 ≤ β*m by positivity,show 0 ≤ β*Δ*m by positivity]

lemma jump_rows {m r : ℕ} (hm : r ≤ m) (hb : 0 < β) (hd : 0 < Δ)
    (i : Basis N) (hi : r ≤ (wall i).card) :
    ∑ j, jump N m β Δ i j * feeExp wall (rate Δ) i j ≤ cap m r β Δ := by
  by_cases hh : (wall i).card ≤ m
  · have he : feeExp wall (rate Δ) i i = 1 := by simp [feeExp]
    simp only [jump,hh,↓reduceIte,add_mul,ite_mul,zero_mul,sum_add_distrib,
      sum_ite_eq,mem_univ,he,mul_one,mul_assoc]
    rw [← Finset.mul_sum]
    have hu := sum_le_sum (s := univ) (fun j _ => paid hd i j)
    rw [← Finset.sum_mul] at hu
    have h₁ := mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_right
      (hop_rows i) (by positivity))) (show 0 ≤ β/2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hi)
      (show 0 ≤ β*Δ by positivity)
    unfold cap tension
    unfold wall at *
    linarith only [h₁,h₂]
  · simpa [jump,hh] using cap_pos hm hb hd

lemma heat_pos (hb : 0 < β) (hd : 0 < Δ) (i : Basis N) (u : Finset Edge) :
    0 ≤ coef (fun v => diagHeat wall (generator N β Δ) 0 v i) u :=
  diag_positive wall _ _ u _ (jump_pos u.card hb hd) (shift_ok _ _ _ _) i

lemma empty_path (m n : ℕ) (β Δ : ℝ) (i : Basis N) (hi : (wall i).card = 0)
    (u : Finset Edge) :
    path wall (jump N m β Δ) 0 n u i i = (tension β Δ * m)^n := by
  have he := card_eq_zero.mp hi
  have hz : allow wall 0 u i = 1 := by simp [allow,gate,he]
  have hh (j : Basis N) : hopping N i j = 0 := by
    change (∑ e ∈ wall i, _) = _
    rw [he,sum_empty]
  induction n with
  | zero => simp [path,hz]
  | succ n ih =>
    rw [path_next,pow_succ']
    simp [jump,hi,hh,hz,ih]

lemma no_empty (N : ℕ) (hb : 0 < β) (hd : 0 < Δ) (hs : s.Nonempty) :
    coef (part wall (generator N β Δ) 0) s ≤ coef (part wall (generator N β Δ) 1) s := by
  let K := jump N s.card β Δ
  let b := tension β Δ * s.card
  have he (r : ℕ) := series_coef wall (generator N β Δ) K r s b
    (fun i hi => shift_ok N s.card β Δ i (card_le_card hi))
  apply le_of_mul_le_mul_left _ (Real.exp_pos b)
  refine hasSum_le (fun n => mul_le_mul_of_nonneg_left ?_ (fac_pos n)) (he 0) (he 1)
  have hh := marked_power wall K (jump_pos _ hb hd) 0 n s
  rw [coef_sub] at hh
  have hz (i : Basis N) : (if (wall i).card = 0 then
      coef (fun u => path wall K 0 n u i i) s else 0) = 0 := by
    split
    · rename_i h
      simp only [K,empty_path _ _ _ _ i h,coef_const,hs.ne_empty,↓reduceIte,mul_zero]
    · rfl
  simp only [hz,sum_const_zero,mul_zero,sub_nonpos] at hh
  exact hh

lemma upper_empty (N : ℕ) (β Δ : ℝ) :
    coef (part wall (generator N β Δ) (s.card+1)) s = 0 := by
  rw [← coef_zero s]
  apply coef_congr
  intro u hu
  unfold part
  refine sum_eq_zero fun i _ => ?_
  have hi : i ∉ states wall (s.card+1) u := by
    intro h
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp h
    have := card_le_card (h₂.trans hu)
    omega
  simp [diagHeat,hi]

end
end QM.ManyBody.XXZ.Order
