/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Order.Peierls
import QM.ManyBody.Lattice.Order.Decay

/-!
# Summation over exact supports in the pinned XXZ magnet

## Main results

* Uniform exponential approach to the saturated longitudinal moment at low temperature.
-/

namespace QM.ManyBody.XXZ.Order
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
noncomputable section

open QM.ManyBody.Ising
open scoped symmDiff

variable {N : ℕ} {s t : Finset Edge}


variable {β Δ : ℝ} {m r : ℕ}

def layers (N : ℕ) (p : Point) (m : ℕ) :=
  (clusters N p).filter fun s => s.card = m

def sliceSet (N : ℕ) (p : Point) (r m : ℕ) :=
  (univ : Finset (Basis N)).filter fun i => wall i ∈ codes r (8*m) p

lemma slice_count (N : ℕ) (p : Point) (r m : ℕ) (hd : 0 < Δ) :
    ((sliceSet N p r m).card : ℝ) ≤ slicePrice Δ ^ r * Real.exp (rate Δ/16 * (8*m : ℕ)) := by
  refine le_trans (Nat.cast_le.mpr ?_) (codes_count r (8*m) p
    (div_pos (rate_pos hd) (by norm_num : (0 : ℝ) < 16)))
  rw [← card_image_of_injective (sliceSet N p r m) wall_inj]
  exact card_le_card (image_subset_iff.mpr fun i hi => (mem_filter.mp hi).2)

def mass (N : ℕ) (β Δ : ℝ) (r : ℕ) := coef (part wall (generator N β Δ) r)

open scoped Classical in
lemma slice_bound (N : ℕ) (p : Point) (hr : 1 ≤ r) (hm : r ≤ m)
    (hb : 0 < β) (hd : 0 < Δ) (hc : ready β Δ) :
    (∑ s ∈ layers N p m, (mass N β Δ r s - mass N β Δ (r+1) s)) ≤
      (tension β Δ*m+1) * Real.exp (-β*Δ/8-rate Δ/2*m) := by
  have hs (s : Finset Edge) (h : s ∈ layers N p m) :
      s ⊆ domain N ∧ s.card = m := by
    obtain ⟨hu,he⟩ := mem_filter.mp h
    exact ⟨mem_powerset.mp (mem_filter.mp hu).1,he⟩
  have ht (s : Finset Edge) (h : s ∈ layers N p m) (i : Basis N)
      (hi : wall i ⊆ s) (he : (wall i).card = r) : i ∈ sliceSet N p r m := by
    obtain ⟨hu,h₁⟩ := mem_filter.mp h
    obtain ⟨_,hl,ha⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨mem_univ _,by rw [← he,← h₁]; exact encode_slice p hl ha hi⟩
  have hD := cap_pos hm hb hd
  refine (layer_estimate wall _ _ (domain N) _ m r hs _ ht (rate_pos hd).le hD
    (jump_pos m hb hd) (shift_ok N m β Δ) (jump_rows hm hb hd)).trans ?_
  rw [mul_comm _ (cap m r β Δ + 1),mul_assoc]
  have h₁ : cap m r β Δ + 1 ≤ tension β Δ*m+1 := by
    unfold cap
    exact add_le_add_left (sub_le_self _ (by positivity)) _
  refine mul_le_mul h₁ ?_ (by positivity) (by unfold tension; positivity)
  exact (mul_le_mul_of_nonneg_right (slice_count N p r m hd) (Real.exp_pos _).le).trans
    (entropy hr hb hd hc)

lemma layer_bound (N : ℕ) (p : Point) (m : ℕ)
    (hb : 0 < β) (hd : 0 < Δ) (hc : ready β Δ) :
    ∑ s ∈ layers N p m, activity N β Δ s ≤
      prefactor Δ * Real.exp (-β*Δ/16) * Real.exp (-rate Δ/4)^m := by
  have hh (s : Finset Edge) (h : s ∈ layers N p m) :
      activity N β Δ s ≤ ∑ j ∈ range m, (mass N β Δ (j+1) s - mass N β Δ (j+1+1) s) := by
    classical
    obtain ⟨hu,he⟩ := mem_filter.mp h
    have hn := Around.nonempty (p := p) (mem_filter.mp hu).2.2
    let f (j : ℕ) := mass N β Δ (j+1) s
    have hz : f m = 0 := by
      unfold f mass
      rw [← he]
      exact upper_empty N β Δ
    change _ ≤ ∑ j ∈ range m, (f j - f (j+1))
    rw [sum_range_sub',hz,sub_zero]
    exact no_empty N hb hd hn
  refine (sum_le_sum hh).trans ?_
  rw [sum_comm]
  refine le_trans ?_ (absorb m hb hd)
  rw [← nsmul_eq_mul,← card_range m,← sum_const,card_range]
  exact sum_le_sum fun j hj => slice_bound N p (Nat.succ_pos j) (mem_range.mp hj) hb hd hc

def amplitude (Δ : ℝ) := prefactor Δ * (1-Real.exp (-rate Δ/4))⁻¹

lemma amplitude_pos (hd : 0 < Δ) : 0 < amplitude Δ :=
  mul_pos (prefactor_pos hd) (inv_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (by linarith [rate_pos hd]))))

theorem saturation (N : ℕ) (p : Point) (hb : 0 < β) (hd : 0 < Δ) (hc : ready β Δ) :
    1/2 - pinnedMoment N p β Δ ≤ amplitude Δ * Real.exp (-β*Δ/16) := by
  let R := range ((domain N).card + 1)
  have he (s : Finset Edge) (hs : s ∈ clusters N p) : s.card ∈ R := by
    classical
    exact mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp (mem_filter.mp hs).1)))
  let q := Real.exp (-rate Δ/4)
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hq' : q < 1 := Real.exp_lt_one_iff.mpr (by linarith [rate_pos hd])
  have hg : ∑ m ∈ R, q^m ≤ (1-q)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hq hq']
    exact (summable_geometric_of_lt_one hq hq').sum_le_tsum R (fun _ _ => by positivity)
  refine (history_peierls N p hb hd).trans ?_
  rw [← sum_fiberwise_of_maps_to he]
  refine (sum_le_sum (s := R) (fun m _ => layer_bound N p m hb hd hc)).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hg (mul_nonneg (prefactor_pos hd).le
    (Real.exp_pos _).le)).trans_eq ?_
  exact mul_right_comm _ _ _

end
end QM.ManyBody.XXZ.Order
