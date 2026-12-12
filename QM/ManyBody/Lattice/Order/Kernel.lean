/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Order.Support

/-!
# Positive expansions of restricted heat traces

## Main results

* Marking a visit to a prescribed set of rows costs at most the length of a closed walk.
-/

namespace QM.ManyBody.XXZ.Order
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
noncomputable section


variable {α ι : Type} [DecidableEq α] [Fintype ι] [DecidableEq ι]
abbrev Family (α ι : Type) := Finset α → Matrix ι ι ℝ
def Positive (A : Family α ι) := ∀ i j s, 0 ≤ coef (fun u => A u i j) s

omit [DecidableEq ι] in
lemma Positive.mul {A B : Family α ι} (ha : Positive A) (hb : Positive B) :
    Positive (fun u => A u * B u) := by
  intro i j s
  simp only [Matrix.mul_apply,coef_sum]
  exact sum_nonneg fun k _ => prod_pos (ha i k) (hb k j) _

lemma Positive.pow {A : Family α ι} (ha : Positive A) (n : ℕ) :
    Positive (fun u => A u ^ n) := by
  induction n with
  | zero =>
    intro i j s
    simp only [pow_zero,Matrix.one_apply,coef_const]
    split_ifs <;> norm_num
  | succ n ih =>
    simp_rw [pow_succ]
    exact ih.mul ha

omit [DecidableEq ι] in
lemma Positive.tr {A : Family α ι} (ha : Positive A) (s : Finset α) :
    0 ≤ coef (fun u => trace (A u)) s := by
  simp only [trace,diag_apply,coef_sum]
  exact sum_nonneg fun i _ => ha i i s

lemma Positive.diff_pow {A B : Family α ι} (ha : Positive A) (hb : Positive B)
    (hd : Positive (fun u => A u - B u)) (n : ℕ) :
    Positive (fun u => A u ^ n - B u ^ n) := by
  induction n with
  | zero =>
    intro i j s
    simp [coef_zero]
  | succ n ih =>
    intro i j s
    have he (u : Finset α) : A u ^ (n+1) - B u ^ (n+1) =
        (A u ^ n - B u ^ n) * A u + B u ^ n * (A u - B u) := by
      rw [pow_succ,pow_succ,Matrix.sub_mul,Matrix.mul_sub]; abel
    simp only [he,Matrix.add_apply,coef_add]
    exact add_nonneg ((ih.mul ha) i j s) (((hb.pow n).mul hd) i j s)

lemma mark {A B : Family α ι} (ha : Positive A) (hb : Positive B)
    (hd : Positive (fun u => A u - B u)) (s : Finset α) (n k : ℕ) :
    coef (fun u => trace ((A u ^ (n+1) - B u ^ (n+1)) * A u ^ k)) s ≤
      (n+1 : ℝ) * coef (fun u => trace ((A u - B u) * A u ^ (n+k))) s := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    have he (u : Finset α) :
        trace ((A u ^ (n+1+1) - B u ^ (n+1+1)) * A u ^ k) =
        trace ((A u ^ (n+1) - B u ^ (n+1)) * A u ^ (k+1)) +
        trace ((A u - B u) * (A u ^ k * B u ^ (n+1))) := by
      have h (X Y : Matrix ι ι ℝ) :
          X ^ (n+1+1) - Y ^ (n+1+1) =
            (X ^ (n+1) - Y ^ (n+1)) * X + Y ^ (n+1) * (X-Y) := by
        rw [pow_succ X (n+1),pow_succ Y (n+1),Matrix.sub_mul,Matrix.mul_sub]; abel
      rw [h,Matrix.add_mul,trace_add,Matrix.mul_assoc,← pow_succ']
      congr 1
      rw [Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc]
    have hp := ((hd.mul (ha.pow k)).mul (ha.diff_pow hb hd (n+1))).tr s
    simp only [Matrix.mul_sub,trace_sub,coef_sub,Matrix.mul_assoc,
      ← pow_add,Nat.add_comm k (n+1)] at hp
    simp only [he,coef_add,Nat.cast_succ]
    have hi := ih (k+1)
    rw [show n+(k+1) = n+1+k by omega] at hi
    linarith only [hi,hp]

variable (w : ι → Finset α) (K : Matrix ι ι ℝ)

/-- Only rows with at least r bonds and inside the allowed support are active. -/
def allow (r : ℕ) (u : Finset α) (i : ι) : ℝ :=
  if r ≤ (w i).card then gate (w i) u else 0

def kernel (r : ℕ) : Family α ι := fun u i j => K i j * allow w r u i

def path (r n : ℕ) (u : Finset α) (i j : ι) :=
  (kernel w K r u ^ n) i j * allow w r u j

omit [DecidableEq ι] [Fintype ι] in
lemma allow_pos (r : ℕ) (i : ι) (s : Finset α) :
    0 ≤ coef (fun u => allow w r u i) s := by
  by_cases h : r ≤ (w i).card
  · simp only [allow,h,↓reduceIte,coef_gate]; split <;> norm_num
  · simp [allow,h,coef_zero]

omit [DecidableEq ι] [Fintype ι] in
lemma kernel_pos (hk : ∀ i j, 0 ≤ K i j) (r : ℕ) : Positive (kernel w K r) := by
  intro i j s
  unfold kernel
  rw [coef_scale]
  exact mul_nonneg (hk i j) (allow_pos _ _ _ _)

lemma path_pos (hk : ∀ i j, 0 ≤ K i j) (r n : ℕ) (i j : ι) (s : Finset α) :
    0 ≤ coef (fun u => path w K r n u i j) s :=
  prod_pos (((kernel_pos w K hk r).pow n) i j) (allow_pos w r j) s

lemma path_next (r n : ℕ) (u : Finset α) (i j : ι) :
    path w K r (n+1) u i j =
      ∑ l, K i l * (allow w r u i * path w K r n u l j) := by
  simp only [path,pow_succ',Matrix.mul_apply,Finset.sum_mul,kernel,mul_assoc]

lemma path_start (r n : ℕ) (u : Finset α) (i j : ι) (h : allow w r u i = 0) :
    path w K r n u i j = 0 := by
  cases n with
  | zero =>
    by_cases he : i = j
    · subst j; simp [path,h]
    · simp [path,he]
  | succ n => simp [path_next,h]

lemma diag_walk (r n : ℕ) (u : Finset α) (i : ι) :
    path w K r (n+1) u i i = (kernel w K r u ^ (n+1)) i i := by
  have ha : allow w r u i = 0 ∨ allow w r u i = 1 := by
    unfold allow gate
    split_ifs <;> simp
  rcases ha with h|h
  · simp [path,pow_succ',Matrix.mul_apply,kernel,h]
  · simp [path,h]

lemma marked_power (hk : ∀ i j, 0 ≤ K i j) (r n : ℕ) (s : Finset α) :
    coef (fun u => (∑ i, path w K r n u i i) - ∑ i, path w K (r+1) n u i i) s ≤
      (n+1 : ℝ) * ∑ i, if (w i).card = r then
        coef (fun u => path w K r n u i i) s else 0 := by
  let A := kernel w K r
  let B := kernel w K (r+1)
  have he (u : Finset α) (i j : ι) : (A u - B u) i j =
      if (w i).card = r then A u i j else 0 := by
    simp only [A,B,Matrix.sub_apply,kernel,allow]
    split_ifs <;> first | omega | ring
  have hp := kernel_pos w K hk r
  have hd : Positive (fun u => A u - B u) := by
    intro i j t
    by_cases h : (w i).card = r
    · simp only [he,h,↓reduceIte]; exact hp i j t
    · simp [he,h,coef_zero]
  have hc (f : ι → Finset α → ℝ) :
      coef (fun u => ∑ i, if (w i).card = r then f i u else 0) s =
        ∑ i, if (w i).card = r then coef (f i) s else 0 := by
    rw [coef_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : (w i).card = r <;> simp [h,coef_zero]
  cases n with
  | zero =>
    simp only [Nat.cast_zero,zero_add,one_mul,← sum_sub_distrib]
    rw [← hc (fun i u => path w K r 0 u i i)]
    refine coef_congr (fun u _ => sum_congr rfl fun i _ => ?_) |>.le
    simp only [path,pow_zero,Matrix.one_apply,↓reduceIte,one_mul,allow]
    split_ifs <;> first | omega | ring
  | succ n =>
    have hm := mark hp (kernel_pos w K hk (r+1)) hd s n 0
    simp only [pow_zero,Matrix.mul_one,add_zero,trace_sub] at hm
    have hr (u : Finset α) : trace ((A u - B u) * A u ^ n) =
        ∑ i, if (w i).card = r then path w K r (n+1) u i i else 0 := by
      simp only [trace,diag_apply,diag_walk,pow_succ',Matrix.mul_apply,he,ite_mul,zero_mul,
        ← ite_sum_zero,A]
    change _ ≤ _ * coef (fun u => trace ((A u - B u) * A u ^ n)) s at hm
    simp_rw [hr] at hm
    rw [hc (fun i u => path w K r (n+1) u i i)] at hm
    refine le_trans ?_ (hm.trans (mul_le_mul_of_nonneg_right (by push_cast; linarith)
      (sum_nonneg fun i _ => ite_nonneg (path_pos w K hk _ _ _ _ _) le_rfl)))
    simp only [diag_walk,trace,diag_apply,le_refl]

end
end QM.ManyBody.XXZ.Order
