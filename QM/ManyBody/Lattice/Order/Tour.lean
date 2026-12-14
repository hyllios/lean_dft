/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Order.Bonds

/-!
# Counting sparse slices of connected histories

## Main results

* The number of possible r-bond slices of an m-bond history is at most C(a)^r exp(a m).
-/

namespace QM.ManyBody.XXZ.Order
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
noncomputable section

open QM.ManyBody.Ising
open scoped symmDiff

variable {N : ℕ} {s t : Finset Edge}


def Linked (s : Finset Edge) :=
  ∀ a ⊆ s, a.Nonempty → a ≠ s → ∃ e ∈ a, ∃ f ∈ s \ a, Close e f

def Around (p : Point) (s : Finset Edge) :=
  ∃ t ⊆ s, Closed t ∧ spin t p ≠ 0

/-- A walk covering exactly s, without a prescribed final vertex. -/
inductive Tour : Edge → ℕ → Finset Edge → Prop
  | stop (e : Edge) : Tour e 0 {e}
  | step {e f : Edge} {n : ℕ} {u : Finset Edge} :
    Close e f → Tour f n u → Tour e (n+1) (insert e u)

lemma Tour.grow {e x y : Edge} {n : ℕ} (h : Tour e n s) (hx : x ∈ s) (hy : Close x y) :
    Tour e (n+2) (insert y s) := by
  have hr : Close y x := ⟨hy.2.1,hy.1,hy.2.2.2,hy.2.2.1⟩
  induction h with
  | stop e =>
    obtain rfl := mem_singleton.mp hx
    simpa [insert_comm] using Tour.step hy (Tour.step hr (Tour.stop x))
  | @step e f n u he h ih =>
    rcases mem_insert.mp hx with rfl|hx
    · simpa [insert_comm] using Tour.step hy (Tour.step hr (Tour.step he h))
    · rw [insert_comm]
      exact Tour.step he (ih hx)

lemma Linked.tour (hs : Linked s) {e : Edge} (he : e ∈ s) :
    ∃ n ≤ 2*s.card, Tour e n s := by
  have grow (k : ℕ) (u : Finset Edge) (hu : u ⊆ s) (hk : s.card ≤ k + u.card)
      (hne : u.Nonempty) (n : ℕ) (hn : n ≤ 2*u.card) (h : Tour e n u) :
      ∃ j ≤ 2*s.card, Tour e j s := by
    induction k generalizing u n with
    | zero =>
      have : u = s := eq_of_subset_of_card_le hu (by simpa using hk)
      subst u; exact ⟨n,hn,h⟩
    | succ k ih =>
      by_cases hh : u = s
      · subst u; exact ⟨n,hn,h⟩
      obtain ⟨x,hx,y,hy,hxy⟩ := hs u hu hne hh
      obtain ⟨hy',hny⟩ := mem_sdiff.mp hy
      have hc := card_insert_of_notMem hny
      exact ih (insert y u) (insert_subset hy' hu) (by omega)
        (insert_nonempty _ _) _ (by omega) (h.grow hx hxy)
  exact grow s.card {e} (singleton_subset_iff.mpr he) (by omega) (singleton_nonempty _) _
    (by omega) (Tour.stop e)

def Within (p q : Point) (j : ℕ) :=
  p.1 ≤ q.1 + (j : ℤ) ∧ q.1 ≤ p.1 + (j : ℤ) ∧
  p.2 ≤ q.2 + (j : ℤ) ∧ q.2 ≤ p.2 + (j : ℤ)

lemma Within.step {p : Point} {e f : Edge} {j : ℕ} (h : Within p e.2 j)
    (he : Close e f) : Within p f.2 (j+2) := by
  unfold Within at *
  unfold Close at he
  omega

lemma Tour.span {e f : Edge} {n : ℕ} (h : Tour e n s) (hf : f ∈ s) :
    Within f.2 e.2 (2*n) := by
  induction h with
  | stop e =>
    obtain rfl := mem_singleton.mp hf
    unfold Within; omega
  | @step e d n u he _ ih =>
    rcases mem_insert.mp hf with rfl|hh
    · unfold Within; omega
    · rw [Nat.mul_succ]
      exact (ih hh).step (e := d) (f := e) ⟨he.2.1,he.1,he.2.2.2,he.2.2.1⟩

def choices (p : Point) (j : ℕ) := (univ : Finset Bool) ×ˢ square p j

def codes : ℕ → ℕ → Point → Finset (Finset Edge)
  | 0, _, _ => {∅}
  | r+1, n, p => (range (n+1)).biUnion fun j =>
    (choices p j).biUnion fun e => (codes r (n-j) e.2).image (insert e)

lemma Tour.encode {e : Edge} {n : ℕ} (h : Tour e n s) (ht : t ⊆ s)
    (p : Point) (j m : ℕ) (hp : Within p e.2 j) (hm : j + 2 * n ≤ m) :
    t ∈ codes t.card m p := by
  have add {v : Finset Edge} {a : Edge} {q : Point} {k l : ℕ}
      (hv : a ∈ v) (hq : Within q a.2 k) (hl : k ≤ l)
      (he : v.erase a ∈ codes (v.erase a).card (l-k) a.2) : v ∈ codes v.card l q := by
    have hc : a ∈ choices q k := by
      simp [choices,square]
      unfold Within at hq; omega
    rw [← card_erase_add_one hv,codes]
    exact mem_biUnion.mpr ⟨k,mem_range.mpr (by omega),mem_biUnion.mpr
      ⟨a,hc,mem_image.mpr ⟨_,he,insert_erase hv⟩⟩⟩
  induction h generalizing t p j m with
  | stop e =>
    by_cases h : e ∈ t
    · have he : t.erase e = ∅ := by ext; simp; grind
      apply add h hp (by omega)
      simp [he,codes]
    · have he : t = ∅ := by ext; simp; grind
      simp [he,codes]
  | @step e f n u he _ ih =>
    by_cases h : e ∈ t
    · apply add h hp (by omega)
      exact ih (by grind) e.2 2 (m-j) (by unfold Within; unfold Close at he; omega) (by omega)
    · exact ih (by grind) p (j+2) m (hp.step he) (by omega)

lemma encode_bounded (p : Point) {m : ℕ} (hm : s.card ≤ m)
    (hs : Linked s) (ha : Around p s) (ht : t ⊆ s) :
    t ∈ codes t.card (8*m) p := by
  obtain ⟨v,hv,hc,h⟩ := ha
  have h₁ := mt (spin_zero (s := v) (p := p)) h
  have h₂ := mt (spin_zero_right (p := p) hc) h
  push Not at h₁ h₂
  obtain ⟨e,he,_,hy,hx⟩ := h₁
  obtain ⟨f,hf,_,_,hf'⟩ := h₂
  obtain ⟨n,hn,hu⟩ := hs.tour (hv he)
  have hh := hu.span (hv hf)
  exact hu.encode ht p (2*n) _ (by unfold Within at *; omega) (by omega)

lemma encode_slice (p : Point) (hs : Linked s) (ha : Around p s) (ht : t ⊆ s) :
    t ∈ codes t.card (8*s.card) p :=
  encode_bounded p le_rfl hs ha ht

def price (a : ℝ) := 2 * (1+8/a)^2 * (1-Real.exp (-a/2))⁻¹

lemma price_pos {a : ℝ} (ha : 0 < a) : 0 < price a := by
  have h := sub_pos.mpr (Real.exp_lt_one_iff.mpr (show -a/2 < 0 by linarith))
  unfold price
  positivity

lemma choices_le (p : Point) (j : ℕ) {a : ℝ} (ha : 0 < a) :
    ((choices p j).card : ℝ) ≤ 2 * (1+8/a)^2 * Real.exp (a/2*j) := by
  have he : (choices p j).card = 2 * (2*j+1)^2 := by
    simp only [choices,card_product,card_univ,Fintype.card_bool,square,Int.card_Icc]
    rw [show (p.1 + (j : ℤ) + 1 - (p.1 - j)).toNat = 2*j+1 by omega,
      show (p.2 + (j : ℤ) + 1 - (p.2 - j)).toNat = 2*j+1 by omega,sq]
  have hu : 2*(j : ℝ)+1 ≤ (1+8/a)*Real.exp (a/4*j) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
    field_simp
    nlinarith [show 0 ≤ a^2*j by positivity]
  rw [he,show a/2*j = a/4*j+a/4*j by ring,Real.exp_add,← sq,mul_assoc,← mul_pow]
  push_cast
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu _) (by norm_num)

lemma codes_count (r n : ℕ) (p : Point) {a : ℝ} (ha : 0 < a) :
    ((codes r n p).card : ℝ) ≤ price a ^ r * Real.exp (a*n) := by
  have hp := price_pos ha
  induction r generalizing n p with
  | zero => simpa [codes] using Real.one_le_exp_iff.mpr (show 0 ≤ a*n by positivity)
  | succ r ih =>
    let q := Real.exp (-a/2)
    let L := 2 * (1+8/a)^2
    have hg : ∑ j ∈ range (n+1), q^j ≤ (1-q)⁻¹ := by
      have hq : 0 ≤ q := (Real.exp_pos _).le
      have hq' : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      rw [← tsum_geometric_of_lt_one hq hq']
      exact (summable_geometric_of_lt_one hq hq').sum_le_tsum _ (fun _ _ => by positivity)
    rw [codes]
    refine le_trans (Nat.cast_le.mpr card_biUnion_le) ?_
    rw [Nat.cast_sum]
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hg
      (show 0 ≤ L * price a^r * Real.exp (a*n) by unfold L; positivity)).trans_eq ?_)
    · rw [Finset.mul_sum]
      apply sum_le_sum
      intro j hj
      refine le_trans (Nat.cast_le.mpr card_biUnion_le) ?_
      rw [Nat.cast_sum]
      refine le_trans (b := ∑ _ ∈ choices p j, price a ^ r * Real.exp (a * (n-j : ℕ)))
        (sum_le_sum fun e _ => (Nat.cast_le.mpr card_image_le).trans (ih _ _)) ?_
      rw [sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (choices_le p j ha) (by positivity)).trans_eq ?_
      unfold q L
      rw [Nat.cast_sub (Nat.lt_succ_iff.mp (mem_range.mp hj)),← Real.exp_nat_mul,
        mul_mul_mul_comm,← Real.exp_add,mul_assoc (2 * _ * _),← Real.exp_add]
      congr 2
      ring
    · rw [pow_succ]
      change _ = price a ^ r * (L * (1-q)⁻¹) * _
      ring

end
end QM.ManyBody.XXZ.Order
