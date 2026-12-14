/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Order.Tour

/-!
# Grouping consecutive travel distances in the wall code

## Main results

* The counting cost per center is quadratic in the inverse tilt.
-/
namespace QM.ManyBody.XXZ.Order
open QM.ManyBody.Ising Finset Real
noncomputable section

private lemma more_distance (r : ℕ) {n m : ℕ} (h : n ≤ m) (p : Point) :
    codes r n p ⊆ codes r m p := by
  induction r generalizing n m p with
  | zero => simp [codes]
  | succ r ih =>
    rw [codes, codes]
    intro A hA
    obtain ⟨j, hj, hj'⟩ := mem_biUnion.mp hA
    obtain ⟨e, he, he'⟩ := mem_biUnion.mp hj'
    exact mem_biUnion.mpr ⟨j, range_mono (Nat.succ_le_succ h) hj,
      mem_biUnion.mpr ⟨e, he, image_mono _ (ih (Nat.sub_le_sub_right h j) _) he'⟩⟩

private lemma coarse (r n b : ℕ) (hb : 0 < b) (p : Point) :
    codes (r+1) n p ⊆ (range (n / b + 1)).biUnion fun q =>
      (choices p ((q+1)*b)).biUnion fun e => (codes r (n-q*b) e.2).image (insert e) := by
  rw [codes]
  intro A hA
  obtain ⟨j, hj, hj'⟩ := mem_biUnion.mp hA
  obtain ⟨e, he, he'⟩ := mem_biUnion.mp hj'
  have hu : j < (j/b+1)*b := (Nat.div_lt_iff_lt_mul hb).mp (by omega)
  refine mem_biUnion.mpr ⟨j/b, mem_range.mpr (Nat.lt_succ_of_le
    (Nat.div_le_div_right (Nat.le_of_lt_succ (mem_range.mp hj)))), mem_biUnion.mpr
      ⟨e, ?_, image_mono _ (more_distance r
        (Nat.sub_le_sub_left (Nat.div_mul_le_self j b) n) _) he'⟩⟩
  simp only [choices, square, mem_product, mem_univ, true_and, mem_Icc] at he ⊢
  omega

def distancePrice (a : ℝ) := 4 * (1 + 8/a)^2 * exp 2

lemma distancePrice_pos (a : ℝ) (ha : 0 < a) : 0 < distancePrice a := by
  unfold distancePrice
  positivity

theorem distance_count (r n : ℕ) (p : Point) {a : ℝ} (ha : 0 < a) (hu : a ≤ 1) :
    ((codes r n p).card : ℝ) ≤ distancePrice a ^ r * exp (a*n) := by
  let b := ⌈2 / a⌉₊
  have hb : 0 < b := Nat.ceil_pos.mpr (by positivity)
  have hlo : 2 ≤ a * b := by rw [mul_comm]; exact (div_le_iff₀ ha).mp (Nat.le_ceil _)
  have hhi : a * b ≤ 3 := by
    have hh := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 / a)) ha
    rw [mul_add, mul_div_cancel₀ _ ha.ne', mul_one] at hh
    unfold b
    linarith
  have hp := distancePrice_pos a ha
  induction r generalizing n p with
  | zero => simpa [codes] using one_le_exp_iff.mpr (show 0 ≤ a*n by positivity)
  | succ r ih =>
    refine (Nat.cast_le.mpr ((card_le_card (coarse r n b hb p)).trans card_biUnion_le)).trans ?_
    rw [Nat.cast_sum]
    let C := distancePrice a ^ (r+1) * exp (a*n)
    refine le_trans (b := ∑ q ∈ range (n/b+1), (C/2) * (1/2)^q) ?_ ?_
    · apply sum_le_sum
      intro q hq
      have hqb := (Nat.le_div_iff_mul_le hb).mp (Nat.le_of_lt_succ (mem_range.mp hq))
      refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
      rw [Nat.cast_sum]
      refine le_trans (b := ∑ _ ∈ choices p ((q+1)*b),
        distancePrice a ^ r * exp (a * (n-q*b : ℕ)))
        (sum_le_sum fun e _ => (Nat.cast_le.mpr card_image_le).trans (ih _ _)) ?_
      rw [sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (choices_le _ _ ha) (by positivity)).trans ?_
      have he : a/2 * (↑((q+1)*b : ℕ)) + a * (↑(n-q*b : ℕ)) ≤
          2 + a*n + (q:ℝ)*(-1) := by
        rw [Nat.cast_sub hqb]
        push_cast
        linarith [mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α := ℝ) q)]
      have hg : exp (-1) ≤ 1 / 2 := by
        rw [exp_neg, ← one_div]
        gcongr
        exact exp_one_gt_two.le
      rw [mul_mul_mul_comm, ← exp_add]
      refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (by positivity)).trans ?_
      rw [exp_add, exp_add, exp_nat_mul]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (exp_pos _).le hg q) (by positivity)) (by positivity)).trans_eq ?_
      unfold C
      rw [pow_succ]
      unfold distancePrice
      ring
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (sum_geometric_two_le _)
      (by unfold C; positivity : 0 ≤ C/2)).trans_eq (by unfold C; ring)

end
end QM.ManyBody.XXZ.Order
