/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Order.Grouped.Tilt
import QM.ManyBody.Lattice.Order.Sum

/-!
# Grouped supports with a minimum perimeter

## Main results

* `paid_mass` sums the restricted activity over all support sizes when
  the minimum perimeter covers the cost of marking a time.
-/
namespace QM.ManyBody.XXZ.Order
open QM.ManyBody.Ising Finset Real
noncomputable section

variable {N j r : ℕ} {β Δ x d : ℝ} {p : Point}

def group (N : ℕ) (p : Point) (Δ : ℝ) (j : ℕ) :=
  (clusters N p).filter fun s => s.card / width Δ = j

private lemma size_range {s : Finset Edge} (hs : s ∈ group N p Δ j) (hd : 0 < Δ) :
    s ⊆ domain N ∧ j * width Δ ≤ s.card ∧ s.card ≤ (j + 1) * width Δ := by
  classical
  obtain ⟨hu, he⟩ := mem_filter.mp hs
  refine ⟨mem_powerset.mp (mem_filter.mp hu).1, ?_, ?_⟩
  · rw [← he]
    exact Nat.div_mul_le_self _ _
  · exact ((Nat.div_lt_iff_lt_mul (width_pos hd)).mp (by omega : s.card / width Δ < j + 1)).le

/-- The travel parameter x can be chosen independently of the inverse
temperature. R is the minimum wall length retained throughout a history. -/
structure Paid (β Δ x d : ℝ) (R : ℕ) : Prop where
  cold : 1 ≤ β
  pos : 0 < x
  tilt : x ≤ Δ
  weak : Δ ≤ 1
  start : 1 ≤ R
  slope : 0 ≤ margin β Δ x
  covers : overhead β x + d ≤ margin β Δ x * R

variable {R : ℕ}

private lemma paid_layer (N : ℕ) (p : Point) (j : ℕ) (hr : R ≤ r)
    (hm : r ≤ (j + 1) * width x) (h : Paid β Δ x d R) :
    (∑ s ∈ group N p x j, (mass N β Δ r s - mass N β Δ (r+1) s)) ≤
      exp (-3 - j - r - d) := by
  classical
  let M := (j + 1) * width x
  have hb : 0 < β := zero_lt_one.trans_le h.cold
  have hd := h.pos.trans_le h.tilt
  have ht (s : Finset Edge) (hs : s ∈ group N p x j) (i : Basis N)
      (hi : wall i ⊆ s) (he : (wall i).card = r) : i ∈ packed N p r M := by
    obtain ⟨_, hl, ha⟩ := mem_filter.mp (mem_filter.mp hs).1
    rw [← he]
    exact pack_slice p (size_range hs h.pos).2.2 hl ha i hi
  have ht' := tiltedCap_nonneg hm hb hd h.pos
  have hl := rate_pos (div_pos h.pos (by norm_num : (0:ℝ) < 8))
  have hu := (width_bounds h.pos (h.tilt.trans h.weak)).2.2.2
  refine (interval_estimate wall _ _ (domain N) _ (j * width x) M r
    (fun s hs => size_range hs h.pos) _ ht hl.le ht'
    (jump_pos M hb hd) (shift_ok N M β Δ) (tilted_rows hm hb hd h.pos h.tilt)).trans ?_
  have hp := h.covers.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr) h.slope)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (packed_distance N p r M (by positivity : 0 < rate (x / 8) / 16) (by linarith))
    (by positivity)) (exp_pos _).le).trans (tilt_cost j h.cold h.pos h.tilt h.weak hp)

private lemma telescoping {s : Finset Edge} {m : ℕ} (hm : s.card ≤ m) :
    mass N β Δ R s = ∑ k ∈ range (m + 1 - R),
      (mass N β Δ (k+R) s - mass N β Δ (k+R+1) s) := by
  let f (k : ℕ) := mass N β Δ (k+R) s
  have hz : f (m + 1 - R) = 0 := by
    unfold f mass
    rw [← coef_zero s]
    apply coef_congr
    intro u hu
    unfold part
    refine sum_eq_zero fun i _ => ?_
    have hi : i ∉ states wall (m + 1 - R + R) u := by
      intro h
      obtain ⟨_, h₁, h₂⟩ := mem_filter.mp h
      have := card_le_card (h₂.trans hu)
      omega
    simp [diagHeat, hi]
  have ht := sum_range_sub' f (m + 1 - R)
  rw [hz, sub_zero] at ht
  simpa only [f, zero_add, Nat.add_right_comm _ 1 R] using ht.symm

private lemma decay (j : ℕ) :
    exp (-(j : ℝ)) ≤ (1/2)^j := by
  rw [← mul_neg_one, exp_nat_mul, exp_neg]
  exact pow_le_pow_left₀ (by positivity) (by rw [← one_div]; gcongr; exact exp_one_gt_two.le) _

lemma paid_group (N : ℕ) (p : Point) (j : ℕ) (h : Paid β Δ x d R) :
    ∑ s ∈ group N p x j, mass N β Δ R s ≤ exp (-d) * (1/8) * (1/2)^j := by
  let M := (j + 1) * width x
  rw [sum_congr rfl (fun s hs => telescoping (N := N) (β := β) (Δ := Δ) (R := R)
    (size_range hs h.pos).2.2), sum_comm]
  refine le_trans (b := ∑ k ∈ range (M + 1 - R),
    (exp (-d) * (1/16) * (1/2)^j) * (1/2)^k) ?_ ?_
  · apply sum_le_sum
    intro k hk
    have hh := mem_range.mp hk
    have hm : k + R ≤ M := by omega
    refine (paid_layer N p j (Nat.le_add_left R k) hm h).trans ?_
    have hr : (1:ℝ) ≤ R := by exact_mod_cast h.start
    refine (exp_le_exp.mpr (show -3 - (j:ℝ) - ↑(k+R : ℕ) - d ≤
      -3 - j - ↑(k+1 : ℕ) - d by push_cast; linarith)).trans ?_
    have he : exp (-4) ≤ 1 / 16 := by
      rw [show (-4:ℝ) = -((4:ℕ) : ℝ) by norm_num]
      convert decay 4 using 1
      norm_num
    rw [sub_eq_add_neg _ d, add_comm _ (-d), exp_add,
      show -3 - (j:ℝ) - ↑(k+1 : ℕ) = -4 + -(j:ℝ) + -(k:ℝ) by push_cast; ring,
      exp_add, exp_add]
    rw [mul_assoc (exp (-d)) (1/16), mul_assoc (exp (-d))]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    exact mul_le_mul (mul_le_mul he (decay j) (by positivity) (by positivity))
      (decay k) (by positivity) (by positivity)
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_geometric_two_le (M + 1 - R))
    (by positivity : 0 ≤ exp (-d) * (1/16:ℝ) * (1/2)^j)).trans_eq (by ring)

theorem paid_mass (N : ℕ) (p : Point) (h : Paid β Δ x d R) :
    ∑ s ∈ clusters N p, mass N β Δ R s ≤ exp (-d) / 4 := by
  classical
  let J := range ((domain N).card + 1)
  have he (s : Finset Edge) (hs : s ∈ clusters N p) : s.card / width x ∈ J :=
    mem_range.mpr (Nat.lt_succ_of_le ((Nat.div_le_self _ _).trans
      (card_le_card (mem_powerset.mp (mem_filter.mp hs).1))))
  rw [← sum_fiberwise_of_maps_to he]
  have ht := sum_le_sum (s := J) fun j _ => paid_group N p j h
  rw [← Finset.mul_sum] at ht
  exact ht.trans ((mul_le_mul_of_nonneg_left (sum_geometric_two_le _)
    (by positivity : 0 ≤ exp (-d) * (1/8))).trans_eq (by ring))

end
end QM.ManyBody.XXZ.Order
