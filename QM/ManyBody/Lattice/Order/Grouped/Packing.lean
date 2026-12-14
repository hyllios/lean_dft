/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Order.Grouped.Distance

/-!
# Sparse centers for closed wall slices

## Main results

* A wall of r bonds admits a cover by radius-twelve squares centered on
  at most r/4 of its bonds. Only those centers need long-range coding.
-/
namespace QM.ManyBody.XXZ.Order
open QM.ManyBody.Ising Finset
noncomputable section

variable {N : ℕ}

private lemma local_four (i : Basis N) (e : Edge) (he : e ∈ wall i) :
    4 ≤ (wall i ∩ choices e.2 6).card := by
  let B (n : ℕ) := wall i ∩ choices e.2 (2*n)
  have hc (n : ℕ) : e ∈ B n := mem_inter.mpr ⟨he, by simp [choices, square]⟩
  have grow (n : ℕ) (hn : n ≤ 3) : n+1 ≤ (B n).card := by
    induction n with
    | zero => exact card_pos.mpr ⟨e, hc 0⟩
    | succ n ih =>
      have h := ih (by omega)
      have hs : B n ⊆ wall i := inter_subset_left
      have ht : B n ⊆ B (n+1) := by
        intro f hf
        simp only [B, choices, square, mem_inter, mem_product, mem_Icc] at hf ⊢
        exact ⟨hf.1, hf.2.1, by omega⟩
      by_cases ha : Apart (B n) (wall i \ B n)
      · have hcl : Closed (B n) := closed_left ha (by
          rw [union_sdiff_of_subset hs]
          exact walls_closed _)
        have hw := walls_inside hcl (hs.trans (walls_subset (mem_powerset.mp i.property)))
        have hne : (inside N (B n)).Nonempty := by
          by_contra! hz
          have hm := hc n
          rw [← hw, in_wall, hz] at hm
          simp at hm
        have hl := perimeter hne
        rw [hw] at hl
        exact le_trans (by omega) (hl.trans (card_le_card ht))
      unfold Apart at ha
      push Not at ha
      obtain ⟨x, hx, y, hy, hxy⟩ := ha
      have hy' : y ∈ B (n+1) := by
        refine mem_inter.mpr ⟨(mem_sdiff.mp hy).1, ?_⟩
        have hx' := (mem_inter.mp hx).2
        simp only [choices, square, mem_product, mem_Icc, mem_univ, true_and] at hx' ⊢
        unfold Close at hxy
        omega
      exact Nat.succ_le_of_lt (lt_of_le_of_lt h (card_lt_card
        ⟨ht, fun h => (mem_sdiff.mp hy).2 (h hy')⟩))
  exact grow 3 le_rfl

/-- A maximal packing of disjoint local neighborhoods, padded to an
exact number of centers to avoid an extra sum over their count. -/
theorem centers (i : Basis N) :
    ∃ A ⊆ wall i, A.card = (wall i).card / 4 ∧
      wall i ⊆ A.biUnion (fun e => choices e.2 12) := by
  let U (A : Finset Edge) := wall i ∩ A.biUnion (fun e => choices e.2 6)
  let F := (wall i).powerset.filter fun A => 4 * A.card ≤ (U A).card
  obtain ⟨A, ha, hmax⟩ := exists_max_image F card
    (show F.Nonempty from ⟨∅, by simp [F]⟩)
  obtain ⟨ha, hk⟩ := mem_filter.mp ha
  have hA := mem_powerset.mp ha
  have hn : 4 * A.card ≤ (wall i).card := hk.trans (card_le_card inter_subset_left)
  obtain ⟨T, ht, hu, he⟩ := exists_subsuperset_card_eq hA
    (by omega : A.card ≤ (wall i).card / 4) (by omega)
  refine ⟨T, hu, he, ?_⟩
  intro e he
  by_contra hh
  have hfar (f : Edge) (hf : f ∈ A) : e ∉ choices f.2 12 :=
    fun h => hh (mem_biUnion.mpr ⟨f, ht hf, h⟩)
  have hne : e ∉ A := fun h => hfar e h (by simp [choices, square])
  have hd : Disjoint (wall i ∩ choices e.2 6) (U A) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨f, hf, hh⟩ := mem_biUnion.mp (mem_inter.mp hy).2
    apply hfar f hf
    have hx' := (mem_inter.mp hx).2
    simp only [choices, square, mem_product, mem_univ, true_and, mem_Icc] at hx' hh ⊢
    omega
  have hi : insert e A ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset he hA), ?_⟩
    have hu : U (insert e A) = (wall i ∩ choices e.2 6) ∪ U A := by
      simp only [U, biUnion_insert, inter_union_distrib_left]
    rw [hu, card_union_of_disjoint hd, card_insert_of_notMem hne]
    have := local_four i e he
    omega
  have hh' := hmax _ hi
  rw [card_insert_of_notMem hne] at hh'
  omega

private def neighborhood (A : Finset Edge) := A.biUnion fun e => choices e.2 12

private lemma local_count (r : ℕ) (A : Finset Edge) (ha : A.card = r / 4) :
    ((powersetCard r (neighborhood A)).card : ℝ) ≤ Real.exp (7 * r) := by
  have hc : (neighborhood A).card ≤ 313 * r := by
    refine (card_biUnion_le_card_mul A (fun e => choices e.2 12) 1250 ?_).trans (by omega)
    intro e _
    simp only [choices, card_product, card_univ, Fintype.card_bool, square, Int.card_Icc]
    rw [show (e.2.1 + (12:ℕ) + 1 - (e.2.1 - (12:ℕ))).toNat = 25 by omega,
      show (e.2.2 + (12:ℕ) + 1 - (e.2.2 - (12:ℕ))).toNat = 25 by omega]
  have hx : 313 ≤ Real.exp 6 := by
    rw [show (6:ℝ) = (6:ℕ) * (1:ℝ) by norm_num, Real.exp_nat_mul]
    exact le_trans (by norm_num : (313:ℝ) ≤ 2.7^6)
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _)
  rw [card_powersetCard]
  refine (Nat.choose_le_pow_div r _).trans ?_
  have h : ((neighborhood A).card : ℝ) ≤ 313 * r := by exact_mod_cast hc
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h r)
    (by positivity)).trans ?_
  rw [mul_pow, mul_div_assoc]
  refine (mul_le_mul (pow_le_pow_left₀ (by norm_num) hx r)
    (Real.pow_div_factorial_le_exp r (by positivity) r) (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

def packed (N : ℕ) (p : Point) (r m : ℕ) :=
  let C := (codes (r / 4) (8*m) p).filter fun A => A.card = r / 4
  (univ : Finset (Basis N)).filter fun i =>
    (wall i).card = r ∧ wall i ∈ C.biUnion fun A => powersetCard r (neighborhood A)

lemma pack_slice (p : Point) {s : Finset Edge} {m : ℕ} (hm : s.card ≤ m)
    (hs : Linked s) (ha : Around p s)
    (i : Basis N) (hi : wall i ⊆ s) : i ∈ packed N p (wall i).card m := by
  obtain ⟨A, hA, hk, hu⟩ := centers i
  have he := encode_bounded p hm hs ha (hA.trans hi)
  rw [hk] at he
  exact mem_filter.mpr ⟨mem_univ _, rfl, mem_biUnion.mpr
    ⟨A, mem_filter.mpr ⟨he, hk⟩, mem_powersetCard.mpr ⟨hu, rfl⟩⟩⟩

private lemma packed_codes (N : ℕ) (p : Point) (r m : ℕ) :
    ((packed N p r m).card : ℝ) ≤
      ((codes (r / 4) (8*m) p).card : ℝ) * Real.exp (7*r) := by
  let C := (codes (r / 4) (8*m) p).filter fun A => A.card = r / 4
  let U := fun A => powersetCard r (neighborhood A)
  have hc : (packed N p r m).card ≤ (C.biUnion U).card := by
    rw [← card_image_of_injective (packed N p r m) wall_inj]
    exact card_le_card (image_subset_iff.mpr fun i hi => (mem_filter.mp hi).2.2)
  refine (Nat.cast_le.mpr (hc.trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum (s := C) fun A h => local_count r A (mem_filter.mp h).2).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
    (Real.exp_pos _).le

theorem packed_distance (N : ℕ) (p : Point) (r m : ℕ) {a : ℝ} (ha : 0 < a) (hu : a ≤ 1) :
    ((packed N p r m).card : ℝ) ≤
      (distancePrice a ^ (r / 4) * Real.exp (a * (8*m : ℕ))) * Real.exp (7*r) := by
  exact (packed_codes N p r m).trans (mul_le_mul_of_nonneg_right
    (distance_count _ _ _ ha hu) (Real.exp_pos _).le)

end
end QM.ManyBody.XXZ.Order
