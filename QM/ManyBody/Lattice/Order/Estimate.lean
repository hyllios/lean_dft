/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Order.Growth
import QM.ManyBody.Lattice.Order.Restricted

/-!
# Bounding the activity of histories by their sparsest slice

## Main results

* A uniform estimate for a range of support sizes with a common minimum slice size.
-/

namespace QM.ManyBody.XXZ.Order
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
noncomputable section


variable {α ι : Type} [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable (w : ι → Finset α) (M K : Matrix ι ι ℝ)

lemma fac_pos (n : ℕ) : 0 ≤ fac n := by unfold fac; positivity

lemma marked_exp (D : ℝ) :
    HasSum (fun n => fac n * ((n+1 : ℝ) * D^n)) ((D+1)*Real.exp D) := by
  have he : HasSum (fun n => fac n * D^n) (Real.exp D) := by
    rw [Real.exp_eq_exp_ℝ]
    have h := NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) D
    simp only [expSeries_apply_eq,smul_eq_mul] at h
    exact h
  have hd : HasSum (fun n => fac n * (n * D^n)) (D * Real.exp D) := by
    apply (hasSum_nat_add_iff' 1).mp
    simp only [sum_range_one,Nat.cast_zero,zero_mul,mul_zero,sub_zero]
    refine (he.mul_left D).congr_fun fun n => ?_
    unfold fac
    rw [Nat.factorial_succ,pow_succ]
    push_cast
    field_simp
  rw [add_mul,one_mul]
  exact (hd.add he).congr_fun fun n => by ring

lemma series_coef (r : ℕ) (s : Finset α) (b : ℝ)
    (h : ∀ i, w i ⊆ s → ∀ j, K i j = M i j + if i = j then b else 0) :
    HasSum (fun n => fac n * coef (fun u => ∑ i, path w K r n u i i) s)
      (Real.exp b * coef (part w M r) s) := by
  let f (n : ℕ) (u : Finset α) := fac n * ∑ i, path w K r n u i i
  have hh (u : Finset α) (hu : u ⊆ s) : HasSum (fun n => f n u) (Real.exp b * part w M r u) := by
    simp only [part,f,Finset.mul_sum]
    exact hasSum_sum fun i _ => path_series w M K r u i b fun x hx =>
      h x ((mem_filter.mp hx).2.2.trans hu)
  have he := coef_series f _ s hh
  simp only [f,coef_scale] at he
  exact he

def Shifted (w : ι → Finset α) (M K : Matrix ι ι ℝ) (m : ℕ) (b : ℝ) :=
  ∀ i, (w i).card ≤ m → ∀ j, K i j = M i j + if i = j then b else 0

lemma diag_positive (s : Finset α) (b : ℝ) (hk : ∀ i j, 0 ≤ K i j)
    (h : Shifted w M K s.card b) (i : ι) :
    0 ≤ coef (fun u => diagHeat w M 0 u i) s := by
  have hh := coef_series (fun n u => fac n * path w K 0 n u i i)
    (fun u => Real.exp b * diagHeat w M 0 u i) s fun u hu =>
      path_series w M K 0 u i b fun x hx =>
        h x (card_le_card ((mem_filter.mp hx).2.2.trans hu))
  simp only [coef_scale] at hh
  apply nonneg_of_mul_nonneg_right _ (Real.exp_pos b)
  rw [← hh.tsum_eq]
  exact tsum_nonneg fun n => mul_nonneg (fac_pos n) (path_pos w K hk _ _ _ _ _)

lemma interval_power (U : Finset α) (S : Finset (Finset α)) (m r : ℕ)
    (hs : ∀ s ∈ S, s ⊆ U ∧ m ≤ s.card) (T : Finset ι)
    (ht : ∀ s ∈ S, ∀ i, w i ⊆ s → (w i).card = r → i ∈ T)
    {l D : ℝ} (hl : 0 ≤ l) (hD : 0 ≤ D)
    (hk : ∀ i j, 0 ≤ K i j)
    (hr : ∀ i, r ≤ (w i).card → ∑ j, K i j * feeExp w l i j ≤ D) (n : ℕ) :
    Real.exp (l*m) * (∑ s ∈ S,
      (coef (fun u => ∑ i, path w K r n u i i) s -
       coef (fun u => ∑ i, path w K (r+1) n u i i) s)) ≤
      T.card * Real.exp (l*r) * ((n+1 : ℝ) * D^n) := by
  let f (i : ι) (u : Finset α) := path w K r n u i i
  let g (i : ι) (s : Finset α) := if (w i).card = r then coef (f i) s else 0
  have h₁ (s : Finset α) (h : s ∈ S) :
      ∑ i, g i s = ∑ i ∈ T, g i s := by
    symm
    refine sum_subset (subset_univ T) fun i _ hi => ?_
    unfold g
    split
    · rename_i he
      exact coef_gate_self (w i) _ (fun u hu =>
        path_start w K r n u i i (by simp [allow,gate,hu])) s (fun hw => hi (ht s h i hw he))
    · rfl
  have h₂ (i : ι) : ∑ s ∈ S, Real.exp (l*m) * g i s ≤ Real.exp (l*r) * D^n := by
    by_cases h : (w i).card = r
    · have he := path_moment w K U hl hD hk r hr n i i
      rw [h] at he
      refine le_trans ?_ he
      unfold moment
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
        (show S ⊆ U.powerset from fun s hs' => mem_powerset.mpr (hs s hs').1)
        (fun s _ _ => mul_nonneg (Real.exp_pos _).le (path_pos w K hk _ _ _ _ _)))
      apply sum_le_sum
      intro s hh
      simp only [g, h, ↓reduceIte, f]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hs s hh).2) hl)) (path_pos w K hk _ _ _ _ _)
    · simp only [g,h,↓reduceIte,mul_zero,sum_const_zero]
      positivity
  have he := sum_le_sum (s := T) fun i _ => h₂ i
  rw [sum_comm,sum_const,nsmul_eq_mul] at he
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ (n+1 : ℝ))).trans_eq (by ring))
  rw [Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun s hh => ?_
  have hu := marked_power w K hk r n s
  rw [coef_sub] at hu
  rw [← Finset.mul_sum,← h₁ s hh,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le

lemma layer_power (U : Finset α) (S : Finset (Finset α)) (m r : ℕ)
    (hs : ∀ s ∈ S, s ⊆ U ∧ s.card = m) (T : Finset ι)
    (ht : ∀ s ∈ S, ∀ i, w i ⊆ s → (w i).card = r → i ∈ T)
    {l D : ℝ} (hl : 0 ≤ l) (hD : 0 ≤ D)
    (hk : ∀ i j, 0 ≤ K i j)
    (hr : ∀ i, r ≤ (w i).card → ∑ j, K i j * feeExp w l i j ≤ D) (n : ℕ) :
    Real.exp (l*m) * (∑ s ∈ S,
      (coef (fun u => ∑ i, path w K r n u i i) s -
       coef (fun u => ∑ i, path w K (r+1) n u i i) s)) ≤
      T.card * Real.exp (l*r) * ((n+1 : ℝ) * D^n) :=
  interval_power w K U S m r
    (fun s h => ⟨(hs s h).1, (hs s h).2.ge⟩) T ht hl hD hk hr n

theorem interval_estimate (U : Finset α) (S : Finset (Finset α)) (m upper r : ℕ)
    (hs : ∀ s ∈ S, s ⊆ U ∧ m ≤ s.card ∧ s.card ≤ upper) (T : Finset ι)
    (ht : ∀ s ∈ S, ∀ i, w i ⊆ s → (w i).card = r → i ∈ T)
    {l D b : ℝ} (hl : 0 ≤ l) (hD : 0 ≤ D)
    (hk : ∀ i j, 0 ≤ K i j) (h : Shifted w M K upper b)
    (hr : ∀ i, r ≤ (w i).card → ∑ j, K i j * feeExp w l i j ≤ D) :
    (∑ s ∈ S, (coef (part w M r) s - coef (part w M (r+1)) s)) ≤
      T.card * (D+1) * Real.exp (l*r-l*m+(D-b)) := by
  let F (a n : ℕ) (s : Finset α) := coef (fun u => ∑ i, path w K a n u i i) s
  have hh (a : ℕ) (s : Finset α) (hx : s ∈ S) :
      HasSum (fun n => fac n * F a n s) (Real.exp b * coef (part w M a) s) :=
    series_coef w M K a s b fun i hi => h i ((card_le_card hi).trans (hs _ hx).2.2)
  have he := (hasSum_sum (s := S) (fun s hx => (hh r s hx).sub (hh (r+1) s hx))).mul_left
    (Real.exp (l*m))
  have hu := (marked_exp D).mul_left ((T.card : ℝ) * Real.exp (l*r))
  simp only [← mul_sub,← Finset.mul_sum] at he
  apply le_of_mul_le_mul_left _ (Real.exp_pos b)
  apply le_of_mul_le_mul_left _ (Real.exp_pos (l*m))
  refine le_trans (hasSum_le ?_ he hu) (le_of_eq ?_)
  · intro n
    rw [mul_left_comm,mul_left_comm _ (fac n)]
    exact mul_le_mul_of_nonneg_left (interval_power w K U S m r
      (fun s h => ⟨(hs s h).1, (hs s h).2.1⟩) T ht hl hD hk hr n) (fac_pos n)
  · rw [Real.exp_add,Real.exp_sub,Real.exp_sub]
    field_simp

theorem layer_estimate (U : Finset α) (S : Finset (Finset α)) (m r : ℕ)
    (hs : ∀ s ∈ S, s ⊆ U ∧ s.card = m) (T : Finset ι)
    (ht : ∀ s ∈ S, ∀ i, w i ⊆ s → (w i).card = r → i ∈ T)
    {l D b : ℝ} (hl : 0 ≤ l) (hD : 0 ≤ D)
    (hk : ∀ i j, 0 ≤ K i j) (h : Shifted w M K m b)
    (hr : ∀ i, r ≤ (w i).card → ∑ j, K i j * feeExp w l i j ≤ D) :
    (∑ s ∈ S, (coef (part w M r) s - coef (part w M (r+1)) s)) ≤
      T.card * (D+1) * Real.exp (l*r-l*m+(D-b)) :=
  interval_estimate w M K U S m m r
    (fun s h => ⟨(hs s h).1, (hs s h).2.ge, (hs s h).2.le⟩) T ht hl hD hk h hr

end
end QM.ManyBody.XXZ.Order
