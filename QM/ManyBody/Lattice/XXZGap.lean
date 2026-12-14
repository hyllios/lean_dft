/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Ising
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Easy-axis spin-half XXZ with pinned plus exterior

In the down-spin basis a broken bond costs (1 + Δ)/2 relative to all plus.
The transverse exchange moves the down spin across an interior broken bond
with matrix element -1/2. Projection onto a fixed exterior suppresses moves
out of the box.

## Main results

* A lower bound on every eigenvalue in the nonempty down-spin sector,
  uniform over the square boxes.
-/

namespace QM.ManyBody.XXZ
open QM.ManyBody.Ising Finset Matrix
noncomputable section

lemma in_wall (R : Finset Point) (e : Edge) :
    e ∈ walls R ↔ ¬ (e.2 ∈ R ↔ across e ∈ R) := by
  have hh := walls_bit R e
  by_cases h : e ∈ walls R <;> by_cases i : e.2 ∈ R <;> by_cases j : across e ∈ R <;>
    simp [bit,h,i,j,twice] at hh ⊢

lemma square_surface (p : Point) (m : ℕ) :
    (walls (square p m)).card ≤ 4 * (2*m+1) := by
  let X := Icc (p.1 - (m : ℤ)) (p.1 + m)
  let Y := Icc (p.2 - (m : ℤ)) (p.2 + m)
  let left := Y.image fun y => (true,p.1-m,y)
  let right := Y.image fun y => (true,p.1+m+1,y)
  let bot := X.image fun x => (false,x,p.2-m)
  let top := X.image fun x => (false,x,p.2+m+1)
  have hs : walls (square p m) ⊆ (left ∪ right) ∪ (bot ∪ top) := by
    rintro ⟨b,x,y⟩
    rw [in_wall]
    cases b <;> simp [square,across,left,right,bot,top,X,Y] <;> omega
  have hx : X.card = 2*m+1 := by unfold X; rw [Int.card_Icc]; omega
  have hy : Y.card = 2*m+1 := by unfold Y; rw [Int.card_Icc]; omega
  have hl : left.card ≤ Y.card := card_image_le
  have hr : right.card ≤ Y.card := card_image_le
  have hb : bot.card ≤ X.card := card_image_le
  have ht : top.card ≤ X.card := card_image_le
  refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
  have := card_union_le left right
  have := card_union_le bot top
  omega

lemma sites (m : ℕ) : (box m).card = (2*m+1)^2 := by
  simp only [box,square,card_product,Int.card_Icc]
  rw [show ((0 : ℤ) + m + 1 - (0 - m)).toNat = 2*m+1 by omega,pow_two]

lemma perimeter {A : Finset Point} (ha : A.Nonempty) : 4 ≤ (walls A).card := by
  obtain ⟨l,hl,hl'⟩ := exists_min_image A Prod.fst ha
  obtain ⟨r,hr,hr'⟩ := exists_max_image A Prod.fst ha
  obtain ⟨b,hb,hb'⟩ := exists_min_image A Prod.snd ha
  obtain ⟨t,ht,ht'⟩ := exists_max_image A Prod.snd ha
  have h1 : (l.1-1,l.2) ∉ A := fun h => by have := hl' _ h; simp at this
  have h2 : (r.1+1,r.2) ∉ A := fun h => by have := hr' _ h; simp at this
  have h3 : (b.1,b.2-1) ∉ A := fun h => by have := hb' _ h; simp at this
  have h4 : (t.1,t.2+1) ∉ A := fun h => by have := ht' _ h; simp at this
  have mem (e : Edge) (h : bit A e.2 + bit A (across e) = 1) : e ∈ walls A := by
    by_contra hn
    rw [← walls_bit] at h
    simp [bit,hn] at h
  let F : Finset Edge := {(true,l), (true,r.1+1,r.2), (false,b), (false,t.1,t.2+1)}
  have sub : F ⊆ walls A := by
    simp only [F,insert_subset_iff,singleton_subset_iff]
    refine ⟨mem _ ?_,mem _ ?_,mem _ ?_,mem _ ?_⟩ <;>
      simp [bit,across,h1,h2,h3,h4,hl,hr,hb,ht]
  have lr : l ≠ (r.1+1,r.2) := fun h => h2 (h ▸ hl)
  have bt : b ≠ (t.1,t.2+1) := fun h => h4 (h ▸ hb)
  exact le_trans (by simp [F,lr,bt]) (card_le_card sub)

abbrev Basis (N : ℕ) := ↥(configs N)

def exchange (e : Edge) (A : Finset Point) :=
  A.image (Equiv.swap e.2 (across e))
lemma exchange_twice (e : Edge) (A : Finset Point) : exchange e (exchange e A) = A := by
  simp [exchange,image_image,Function.comp_def]

lemma preserved (e : Edge) (A : Finset Point) :
    e ∈ walls (exchange e A) ↔ e ∈ walls A := by
  let g := Equiv.swap e.2 (across e)
  have he (x : Point) : x ∈ exchange e A ↔ g x ∈ A := by
    constructor
    · intro h
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      simpa [g] using hy
    · intro h
      exact mem_image.mpr ⟨g x,h,by simp [g]⟩
  have hb : bit (walls (exchange e A)) e = bit (walls A) e := by
    rw [walls_bit,walls_bit,add_comm]
    simp [bit,he,g]
  by_cases h : e ∈ walls (exchange e A) <;> by_cases k : e ∈ walls A <;>
    simp [bit,h,k] at hb ⊢

variable {N : ℕ}

def hopping (N : ℕ) : Matrix (Basis N) (Basis N) ℝ :=
  fun A B => ∑ e ∈ walls A.val, if exchange e A.val = B.val then 1 else 0

lemma hop_symm (A B : Basis N) : hopping N A B = hopping N B A := by
  have move (a b : Finset Point) (e : Edge) (h : e ∈ walls a) (he : exchange e a = b) :
      e ∈ walls b ∧ exchange e b = a := by
    subst b
    exact ⟨(preserved _ _).mpr h,exchange_twice _ _⟩
  unfold hopping
  rw [← sum_filter, ← sum_filter]
  congr 1
  ext e
  simp only [mem_filter]
  exact ⟨fun h => move _ _ e h.1 h.2, fun h => move _ _ e h.1 h.2⟩

lemma hop_rows (A : Basis N) : ∑ B, hopping N A B ≤ ((walls A.val).card : ℝ) := by
  unfold hopping
  rw [sum_comm]
  apply le_trans _ (show (∑ _ ∈ walls A.val, (1 : ℝ)) ≤ _ by simp)
  apply sum_le_sum
  intro e _
  by_cases h : exchange e A.val ∈ configs N
  · let B : Basis N := ⟨_,h⟩
    rw [sum_eq_single B]
    · simp [B]
    · intro C _ hc
      exact ite_eq_right fun he => hc (Subtype.ext he.symm)
    · simp
  · have hn (B : Basis N) : exchange e A.val ≠ B.val := fun he => h (he.symm ▸ B.property)
    simp [hn]

/-- Spin half, unit ferromagnetic exchange, plus exterior and zero applied field.
The all-plus energy has been subtracted. -/
def pinned (N : ℕ) (Δ : ℝ) : Matrix (Basis N) (Basis N) ℝ :=
  diagonal (fun A => (1 + Δ) / 2 * (walls A.val).card) - (1/2 : ℝ) • hopping N

theorem pinned_symm (N : ℕ) (Δ : ℝ) : (pinned N Δ).IsSymm := by
  ext A B
  simp only [transpose_apply,pinned,Matrix.sub_apply,Matrix.smul_apply,diagonal_apply,
    hop_symm B A,eq_comm (a := B) (b := A)]
  split <;> simp_all

private lemma div_sum_two {ι : Type*} [Fintype ι] (g : ι → ℝ) :
    (∑ i, g i) / 2 = ∑ i, g i / 2 := by simp only [div_eq_mul_inv, Finset.sum_mul]

private lemma kinetic (v : Basis N → ℝ) :
    ∑ A, v A * (hopping N *ᵥ v) A ≤ ∑ A, ((walls A.val).card : ℝ) * v A ^ 2 := by
  let T := hopping N
  have hp (A B : Basis N) : 0 ≤ T A B := by
    unfold T hopping
    exact sum_nonneg fun _ _ => by split <;> norm_num
  have h : ∑ A, ∑ B, T A B * v A ^ 2 ≤ ∑ A, ((walls A.val).card : ℝ) * v A ^ 2 := by
    apply sum_le_sum
    intro A _
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hop_rows A) (sq_nonneg _)
  have he : ∑ A, ∑ B, T A B * v B ^ 2 = ∑ A, ∑ B, T A B * v A ^ 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun A _ => sum_congr rfl fun B _ => by rw [show T B A = T A B from hop_symm _ _]
  calc
    _ ≤ (∑ A, ∑ B, T A B * v A ^ 2) / 2 + (∑ A, ∑ B, T A B * v B ^ 2) / 2 := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, div_sum_two, ← sum_add_distrib]
      refine sum_le_sum fun A _ => sum_le_sum fun B _ => ?_
      change v A * (T A B * v B) ≤ _
      nlinarith only [mul_nonneg (hp A B) (sq_nonneg (v A - v B))]
    _ ≤ _ := by rw [he]; linarith

/-- Operator lower bound by the diagonal Ising wall energy with coupling Δ. -/
theorem wall_energy (Δ : ℝ) (v : Basis N → ℝ) :
    ∑ A, Δ / 2 * (walls A.val).card * v A ^ 2 ≤ ∑ A, v A * (pinned N Δ *ᵥ v) A := by
  have hh := kinetic v
  calc
    _ = (∑ A, (1+Δ) / 2 * (walls A.val).card * v A ^ 2) -
        (∑ A, ((walls A.val).card : ℝ) * v A ^ 2) / 2 := by
      rw [div_sum_two, ← sum_sub_distrib]
      exact sum_congr rfl fun A _ => by ring
    _ ≤ (∑ A, (1+Δ) / 2 * (walls A.val).card * v A ^ 2) -
        (∑ A, v A * (hopping N *ᵥ v) A) / 2 := by linarith
    _ = _ := by
      rw [div_sum_two, ← sum_sub_distrib, pinned, sub_mulVec, smul_mulVec]
      apply sum_congr rfl
      intro A _
      simp only [Pi.sub_apply, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      ring

def plus (N : ℕ) : Basis N := ⟨∅,mem_powerset.mpr (empty_subset _)⟩

theorem plus_ground (N : ℕ) (Δ : ℝ) : pinned N Δ *ᵥ Pi.single (plus N) 1 = 0 := by
  ext A
  rw [mulVec_single_one]
  change pinned N Δ A (plus N) = 0
  rw [(pinned_symm N Δ).apply]
  simp [pinned,diagonal_apply,hopping,plus,walls,frame]

/-- Every vector orthogonal to the all-plus vector costs at least 2Δ per
unit squared norm, independently of the size of the box. -/
theorem pinned_gap {Δ : ℝ} (hd : 0 < Δ) (v : Basis N → ℝ) (hv : v (plus N) = 0) :
    2 * Δ * (∑ A, v A ^ 2) ≤ ∑ A, v A * (pinned N Δ *ᵥ v) A := by
  apply le_trans _ (wall_energy Δ v)
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro A _
  by_cases ha : A = plus N
  · simp [ha,hv]
  have hn : A.val.Nonempty := nonempty_iff_ne_empty.mpr fun h => ha (Subtype.ext h)
  have h : (4 : ℝ) ≤ (walls A.val).card := by exact_mod_cast perimeter hn
  exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

end
end QM.ManyBody.XXZ
