/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Order.Blocks.Profile
import QM.ManyBody.Lattice.Order.Blocks.Subsolution
import QM.ManyBody.Lattice.Order.Blocks.Deviation

/-!
# Many disjoint mobile spin deviations

## Main results

* For each subset of the grid cells there is a positive trial vector
  with one down spin per occupied cell. Its hopping energy is controlled
  by the sum of the one-spin estimates.
-/

namespace QM.ManyBody.XXZ.Blocks.Packet
open QM.ManyBody.Ising Finset Matrix Magnon
noncomputable section

variable {N d m : ℕ} {S : Finset Point} {a : Basis N} {β Δ : ℝ}

def sector (N d : ℕ) (S : Finset Point) : Finset (Basis N) :=
  univ.filter fun a => a.val.image (tile N d) = S ∧ a.val.card = S.card

def packet (d : ℕ) (S : Finset Point) (a : Basis N) :=
  if a ∈ sector N d S then productAt (bump N d) a.val else 0

lemma nonneg (hd : 2 ≤ d) (S : Finset Point) (a : Basis N) : 0 ≤ packet d S a := by
  unfold packet
  split
  · exact prod_nonneg fun x _ => bump_nonneg hd x
  · exact le_rfl

lemma support (ha : 0 < packet d S a) : a ∈ sector N d S := by
  by_contra hn
  simp [packet, hn] at ha

lemma exists_pos (hd : 2 ≤ d) (hm : d * m ≤ 2 * N + 1) (hs : S ⊆ cells m) :
    ∃ a : Basis N, 0 < packet d S a := by
  have he : (S.image (anchor N d)).image (tile N d) = S := by
    simp [image_image, Function.comp_def, anchor_eq hd]
  have hi : Function.Injective (anchor N d) :=
    Function.LeftInverse.injective (f := anchor N d) (g := tile N d) (anchor_eq hd N)
  have hc : S.image (anchor N d) ⊆ Ising.box N := by
    intro x hx
    apply in_box hd hm
    exact hs (he ▸ mem_image_of_mem (tile N d) hx)
  let a : Basis N := ⟨_, mem_powerset.mpr hc⟩
  have ha : a ∈ sector N d S := mem_filter.mpr
    ⟨mem_univ _, he, card_image_of_injective _ hi⟩
  refine ⟨a, ?_⟩
  rw [packet, ite_eq_left ha]
  apply prod_pos
  intro x hx
  obtain ⟨z,_,rfl⟩ := mem_image.mp (show x ∈ S.image (anchor N d) from hx)
  exact anchor_pos hd _ _

private lemma occupied (ha : 0 < packet d S a) :
    a.val.image (tile N d) = S ∧ a.val.card = S.card :=
  (mem_filter.mp (support ha)).2

private lemma positive_at (hd : 2 ≤ d) (ha : 0 < packet d S a) {x : Point}
    (hx : x ∈ a.val) : 0 < bump N d x := by
  refine lt_of_le_of_ne (bump_nonneg hd _) ?_
  intro he
  rw [packet, ite_eq_left (support ha), productAt, prod_eq_zero hx he.symm] at ha
  exact lt_irrefl _ ha

private lemma isolated (hd : 2 ≤ d) (ha : 0 < packet d S a) {x : Point}
    (hx : x ∈ a.val) {e : Edge} (he : e ∈ shell x) : move e x ∉ a.val := by
  intro hy
  have hi : Set.InjOn (tile N d) a.val := injOn_of_card_image_eq
    (by rw [(occupied ha).1, (occupied ha).2])
  have heq := hi hx hy (tile_eq hd (positive_at hd ha hx) (positive_at hd ha hy) (near he))
  rcases (mem_shell x e).mp he with rfl | rfl
  · exact ends e (by simpa [move] using heq)
  · exact ends e (by simpa [move] using heq.symm)

private lemma endpoints {x : Point} {e : Edge} (he : e ∈ shell x) :
    (x = e.2 ∧ move e x = across e) ∨ (x = across e ∧ move e x = e.2) := by
  rcases (mem_shell x e).mp he with rfl | rfl
  · exact Or.inl ⟨rfl, Equiv.swap_apply_left _ _⟩
  · exact Or.inr ⟨rfl, Equiv.swap_apply_right _ _⟩

private lemma stationary {x y : Point} {e : Edge} (he : e ∈ shell x) (hx : y ≠ x)
    (hy : y ≠ move e x) : move e y = y := by
  rcases endpoints he with ⟨h,k⟩ | ⟨h,k⟩
  · exact Equiv.swap_apply_of_ne_of_ne (hx ∘ (·.trans h.symm)) (hy ∘ (·.trans k.symm))
  · exact Equiv.swap_apply_of_ne_of_ne (hy ∘ (·.trans k.symm)) (hx ∘ (·.trans h.symm))

private lemma separate (hd : 2 ≤ d) (ha : 0 < packet d S a) :
    (a.val : Set Point).PairwiseDisjoint shell := by
  intro x hx y hy hxy
  apply disjoint_left.mpr
  intro e he hf
  have hn := isolated hd ha hx he
  have hk := stationary he hxy.symm (ne_of_mem_of_not_mem hy hn)
  rcases endpoints hf with ⟨h,k⟩ | ⟨h,k⟩
  · exact ends e (h.symm.trans (hk.symm.trans k))
  · exact ends e (k.symm.trans (hk.trans h))

private lemma broken (hd : 2 ≤ d) (ha : 0 < packet d S a) :
    walls a.val = a.val.biUnion shell := by
  apply Subset.antisymm (walls_subset (Subset.refl _))
  intro e he
  obtain ⟨x,hx,he⟩ := mem_biUnion.mp he
  have hn := isolated hd ha hx he
  rw [in_wall]
  intro hh
  apply hn
  rcases endpoints he with ⟨h,k⟩ | ⟨h,k⟩
  · rw [k]; exact hh.mp (h ▸ hx)
  · rw [k]; exact hh.mpr (h ▸ hx)

set_option maxHeartbeats 600000 in -- Reindex both support and amplitude under exchange.
private lemma edge (hd : 2 ≤ d) (hm : d * m ≤ 2 * N + 1) (hs : S ⊆ cells m)
    (ha : 0 < packet d S a) {x : Point} (hx : x ∈ a.val) {e : Edge} (he : e ∈ shell x) :
    productAt (bump N d) (a.val.erase x) * bump N d (move e x) ≤
      ∑ b : Basis N, (if exchange e a.val = b.val then (1 : ℝ) else 0) * packet d S b := by
  have hp (b : Basis N) : 0 ≤ (if exchange e a.val = b.val then (1 : ℝ) else 0) *
      packet d S b := mul_nonneg (by split <;> norm_num) (nonneg hd _ _)
  rcases (bump_nonneg (N := N) hd (move e x)).eq_or_lt with hz | hz
  · rw [← hz, mul_zero]
    exact sum_nonneg fun b _ => hp b
  have hf (y : Point) (hy : y ∈ a.val) (hne : y ≠ x) : move e y = y := by
    exact stationary he hne (ne_of_mem_of_not_mem hy (isolated hd ha hx he))
  have ht : (exchange e a.val).image (tile N d) = S := by
    rw [exchange, image_image, ← (occupied ha).1]
    apply image_congr
    intro y hy
    change tile N d (move e y) = _
    by_cases h : y = x
    · subst y
      exact (tile_eq hd (positive_at hd ha hx) hz (near he)).symm
    rw [hf y hy h]
  have hc : exchange e a.val ⊆ Ising.box N := fun y hy =>
    in_box hd hm (hs (ht ▸ mem_image_of_mem (tile N d) hy))
  let b : Basis N := ⟨_, mem_powerset.mpr hc⟩
  have hb : b ∈ sector N d S := mem_filter.mpr ⟨mem_univ _, ht, by
    change (exchange e a.val).card = _
    rw [exchange, card_image_of_injective _ (Equiv.swap _ _).injective, (occupied ha).2]⟩
  refine le_trans ?_ (single_le_sum (fun j _ => hp j) (mem_univ b))
  rw [ite_eq_left (show exchange e a.val = b.val from rfl), one_mul, packet, ite_eq_left hb]
  change _ ≤ ∏ z ∈ a.val.image (move e), bump N d z
  rw [prod_image (move e).injective.injOn, ← prod_erase_mul a.val _ hx]
  exact le_of_eq (congrArg (· * bump N d (move e x)) (prod_congr rfl fun y hy =>
    congrArg (bump N d) (hf y (mem_erase.mp hy).2 (mem_erase.mp hy).1).symm))

set_option maxHeartbeats 800000 in -- Reindex the hopping sum by four edges per site.
private lemma kinetic (hd : 2 ≤ d) (hm : d * m ≤ 2 * N + 1) (hs : S ⊆ cells m)
    (ha : 0 < packet d S a) :
    a.val.card * ((4 - 24 / (d : ℝ) ^ 2) * packet d S a) ≤
      ∑ b, hopping N a b * packet d S b := by
  simp only [hopping, Finset.sum_mul]
  rw [sum_comm, broken hd ha, sum_biUnion (separate hd ha), ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro x hx
  refine le_trans ?_ (sum_le_sum fun e he => edge hd hm hs ha hx he)
  rw [← Finset.mul_sum, packet, ite_eq_left (support ha)]
  have he : productAt (bump N d) a.val =
      productAt (bump N d) (a.val.erase x) * bump N d x :=
    (prod_erase_mul _ _ hx).symm
  rw [he, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (bump_sum hd (positive_at hd ha hx))
    (prod_nonneg fun y _ => bump_nonneg hd y)

private lemma perimeter_bound (hd : 2 ≤ d) (ha : 0 < packet d S a) :
    ((walls a.val \ walls (Ising.box N)).card : ℝ) ≤ 4 * a.val.card := by
  have he (x : Point) : (shell x).card = 4 := by
    rcases x with ⟨i,j⟩
    simp [shell]
  have hc := card_le_card (sdiff_subset :
    walls a.val \ walls (Ising.box N) ⊆ walls a.val)
  rw [broken hd ha, card_biUnion (separate hd ha)] at hc
  simp only [he, sum_const, smul_eq_mul] at hc
  rw [mul_comm, broken hd ha]
  exact_mod_cast hc

/-- Dimensionless cost per occupied square. -/
def energy (β Δ : ℝ) (d : ℕ) := β * (2 * Δ + 12 / (d : ℝ) ^ 2)

lemma trial_lower (hd : 2 ≤ d) (hm : d * m ≤ 2 * N + 1) (hs : S ⊆ cells m)
    (hb : 0 < β) (hΔ : 0 ≤ Δ) (a : Basis N) :
    (-energy β Δ d * S.card) * packet d S a ≤
      ∑ b, fieldGen N β Δ 0 a b * packet d S b := by
  rcases (nonneg hd S a).eq_or_lt with hz | ha
  · rw [← hz, mul_zero]
    apply sum_nonneg
    intro b _
    by_cases h : a = b
    · simp [← h, ← hz]
    exact mul_nonneg (field_off N hb.le Δ 0 a b h) (nonneg hd _ _)
  have he := mul_le_mul_of_nonneg_left (kinetic hd hm hs ha) hb.le
  have hu := mul_le_mul_of_nonneg_right (perimeter_bound hd ha)
    (show 0 ≤ β * (1 + Δ) * packet d S a by positivity)
  rw [← (occupied ha).2]
  simp only [fieldGen, freeHamiltonian, Matrix.smul_apply, Matrix.sub_apply, diagonal_apply,
    smul_eq_mul, zero_mul, sub_zero, mul_sub, sub_mul, mul_ite, ite_mul, mul_zero,
    sum_sub_distrib, sum_ite_eq, mem_univ, ↓reduceIte, mul_assoc, ← Finset.mul_sum, energy]
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he, hu]

/-- Every subset of the grid has a distinct sector contributing at
least the Boltzmann factor of its confined one-spin modes. -/
theorem sector_trace (hd : 2 ≤ d) (hm : d * m ≤ 2 * N + 1) (hs : S ⊆ cells m)
    (hb : 0 < β) (hΔ : 0 ≤ Δ) :
    Real.exp (-energy β Δ d * S.card) ≤ ∑ a ∈ sector N d S, Blocks.weight β Δ 0 a :=
  support_trace (field_off N hb.le Δ 0) (field_symm N β Δ 0) (nonneg hd S)
    (exists_pos hd hm hs) (trial_lower hd hm hs hb hΔ) _ (fun _ => support)

end
end QM.ManyBody.XXZ.Blocks.Packet
