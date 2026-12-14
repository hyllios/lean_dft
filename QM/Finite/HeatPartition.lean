/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.HeatMixture
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A finite measurement of a quadratic perturbation

## Main results

* `partition_trial` permits any finite family of weights whose squares sum to one.
* `quadratic_trace` bounds a quadratic diagonal perturbation using a finite
  grid of linear perturbations and a bound on local changes.
-/
namespace QM.Finite.HeatTrace
open Matrix NormedSpace Finset
open scoped Matrix.Norms.Operator
noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} {r : ℝ}

theorem partition_trial (ha : A.IsSymm) (s : Finset κ)
    (B : κ → Matrix ι ι ℝ) (hb : ∀ k ∈ s, (B k).IsSymm)
    (f : κ → ι → ℝ) (hw : ∀ i, ∑ k ∈ s, f k i ^ 2 = 1)
    (he : ∀ i, ∑ j, |(A - ∑ k ∈ s, sandwich (f k) (B k)) i j| ≤ r) :
    trace (exp A) ≤ Real.exp r * ∑ k ∈ s, trace (exp (B k)) := by
  have hh : (∑ k ∈ s, sandwich (f k) (B k)).IsSymm := by
    rw [Matrix.IsSymm,transpose_sum]
    exact sum_congr rfl fun k hk => by simp [sandwich,(hb k hk).eq,Matrix.mul_assoc]
  have hr := row_estimate ha (ha.sub hh) he
  rw [Matrix.sub_mul,trace_sub,Matrix.sum_mul,trace_sum] at hr
  have hf (k : κ) (hk : k ∈ s) (i : ι) : f k i ^ 2 ≤ 1 :=
    (single_le_sum (f := fun l => f l i^2) (fun l _ => sq_nonneg _) hk).trans_eq (hw i)
  have ht := sum_le_sum (s := s) fun k hk => trial_weight ha (hb k hk) _ (hf k hk) (-r)
  have hd (U : Matrix ι ι ℝ) :
      (∑ k ∈ s, ∑ i, f k i ^ 2 * U i i) = trace U := by
    rw [sum_comm]
    simp only [← Finset.sum_mul,hw,one_mul,Matrix.trace,diag_apply]
  simp only [sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,sandwich_trace,hd,neg_neg] at ht
  linarith only [hr,ht]

open Real (cos pi_le_four cos_pi_div_two cos_pi_div_two_sub cos_sq_add_sin_sq abs_cos_sub_cos_le)
open scoped Real

/-- Cosine on a unit interval, extended by reflection and zero. -/
def window (j : ℕ) (x : ℝ) := cos (π/2 * min |x - j| 1)

lemma window_zero {j : ℕ} {x : ℝ} (h : 1 ≤ |x - j|) : window j x = 0 := by
  rw [window,min_eq_right h,mul_one,cos_pi_div_two]

lemma window_support {j m : ℕ} {x : ℝ} (h : (m : ℝ) ≤ x) (h' : x ≤ m + 1)
    (hn : j ∉ ({m,m+1} : Finset ℕ)) : window j x = 0 := by
  simp only [mem_insert,mem_singleton,not_or] at hn
  apply window_zero
  rcases Nat.lt_or_ge j m with hl|hl
  · have hu : (j:ℝ)+1 ≤ m := by exact_mod_cast hl
    linarith only [hu,h,le_abs_self (x-j)]
  have hu : (m:ℝ)+2 ≤ j := by exact_mod_cast (show m+2 ≤ j by omega)
  linarith only [hu,h',neg_le_abs (x-j)]

lemma window_sq {m : ℕ} {x : ℝ} (h : (m : ℝ) ≤ x) (h' : x ≤ m + 1) :
    window m x ^ 2 + window (m+1) x ^ 2 = 1 := by
  have hv : |x - ((m+1:ℕ):ℝ)| = (m:ℝ)+1-x := by
    rw [Nat.cast_add,Nat.cast_one,abs_of_nonpos (by linarith),neg_sub]
  rw [window,window,hv,abs_of_nonneg (by linarith : 0 ≤ x - (m:ℝ)),
    min_eq_left (by linarith : x - (m:ℝ) ≤ 1),
    min_eq_left (by linarith : (m:ℝ)+1-x ≤ 1),
    show π/2 * ((m:ℝ)+1-x) = π/2 - π/2 * (x-m) by ring,cos_pi_div_two_sub]
  exact cos_sq_add_sin_sq _


lemma window_sum {x : ℝ} {m : ℕ} (h : 0 ≤ x) (h' : x ≤ m) :
    ∑ j ∈ range (m+2), window j x ^ 2 = 1 := by
  let k := ⌊x⌋₊
  have hl : (k:ℝ) ≤ x := Nat.floor_le h
  have hu : x ≤ k+1 := (Nat.lt_floor_add_one x).le
  have hm : k ≤ m := by exact_mod_cast hl.trans h'
  have hs : ({k,k+1} : Finset ℕ) ⊆ range (m+2) := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rw [mem_range]
    omega
  rw [← sum_subset hs (fun j _ hj => by rw [window_support hl hu hj]; norm_num),
    sum_insert (by simp),sum_singleton]
  exact window_sq hl hu

lemma window_lipschitz (j : ℕ) (x y : ℝ) :
    |window j x - window j y| ≤ 2 * |x-y| := by
  refine (abs_cos_sub_cos_le _ _).trans ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ π/2)]
  have he : |min |x-j| 1 - min |y-j| 1| ≤ |x-y| := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ (by simp))
    exact (abs_abs_sub_abs_le _ _).trans_eq (by ring_nf)
  exact mul_le_mul (by linarith [pi_le_four]) he (abs_nonneg _) (by norm_num)

lemma window_change {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (m : ℕ) :
    ∑ j ∈ range (m+2), (window j x - window j y) ^ 2 ≤ 16 * (x-y)^2 := by
  let s (t : ℝ) := ({⌊t⌋₊,⌊t⌋₊+1} : Finset ℕ)
  let F := s x ∪ s y
  have hc (t : ℝ) : (s t).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  have hh : (F.card:ℝ) ≤ 4 :=
    by exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add (hc x) (hc y))
  have hz (j : ℕ) (_ : j ∈ range (m+2)) (hj : j ∉ range (m+2) ∩ F) :
      (window j x - window j y)^2 = 0 := by
    have hu : j ∉ s x ∪ s y := fun hj' => hj (mem_inter.mpr ⟨by assumption,hj'⟩)
    rw [mem_union,not_or] at hu
    rw [window_support (Nat.floor_le hx) (Nat.lt_floor_add_one x).le hu.1,
      window_support (Nat.floor_le hy) (Nat.lt_floor_add_one y).le hu.2]
    norm_num
  rw [← sum_subset inter_subset_left hz]
  calc
    _ ≤ ∑ _j ∈ range (m+2) ∩ F, (2 * |x-y|)^2 := by
      exact sum_le_sum fun j _ => by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (window_lipschitz j x y) 2
    _ ≤ 4 * (2 * |x-y|)^2 := by
      rw [sum_const,nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact le_trans (by gcongr; exact inter_subset_right) hh
    _ = _ := by rw [mul_pow,sq_abs]; ring

omit [Fintype ι] [DecidableEq ι] in
lemma partition_change {s : Finset κ} {f : κ → ι → ℝ} (hw : ∀ i, ∑ k ∈ s, f k i ^ 2 = 1)
    (i j : ι) :
    1 - (∑ k ∈ s, f k i * f k j) = (∑ k ∈ s, (f k i - f k j)^2) / 2 := by
  simp only [sub_sq, mul_assoc, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, hw]
  ring


def coordinate (m : ℕ) (x : ℝ) := (m:ℝ) * (x+2)

def slopeAt (m j : ℕ) := min 8 (4 * ((j:ℝ)/m - 2))

lemma slopeAt_range (m j : ℕ) : |slopeAt m j| ≤ 8 := by
  rw [slopeAt,abs_le]
  constructor
  · exact le_min (by norm_num) (by linarith only [show (0:ℝ) ≤ j / (m:ℝ) by positivity])
  exact min_le_left _ _

lemma slopeAt_close {m j : ℕ} (hm : 0 < m) {x : ℝ} (hx : |x| ≤ 2)
    (hj : window j (coordinate m x) ≠ 0) :
    |4*x - slopeAt m j| ≤ 4 / m := by
  have hh : |coordinate m x - j| ≤ 1 :=
    (lt_of_not_ge (fun h => hj (window_zero h))).le
  have ht := abs_min_sub_min_le_max 8 (4*x) 8 (4*((j:ℝ)/m-2))
  rw [min_eq_right (by linarith only [(abs_le.mp hx).2] : 4*x ≤ 8)] at ht
  refine ht.trans (max_le (by rw [sub_self,abs_zero]; positivity) ?_)
  rw [show 4*x-4*((j:ℝ)/m-2) = 4/m*(coordinate m x-j) by
    unfold coordinate; field_simp; ring,abs_mul,abs_of_pos (by positivity : 0 < (4:ℝ)/m)]
  exact mul_le_of_le_one_right (by positivity) hh

def tangentLine (a u x : ℝ) := a * (u*x - u^2/8)

lemma tangent_close {m j : ℕ} (hm : 0 < m) {x a : ℝ} (hx : |x| ≤ 2) (ha : 0 ≤ a)
    (hj : window j (coordinate m x) ≠ 0) :
    |2*a*x^2 - tangentLine a (slopeAt m j) x| ≤ 2*a/m^2 := by
  rw [tangentLine,show 2*a*x^2 - a*(slopeAt m j*x-slopeAt m j^2/8) =
    a/8*(4*x-slopeAt m j)^2 by ring,abs_of_nonneg (by positivity)]
  have he := pow_le_pow_left₀ (abs_nonneg _) (slopeAt_close hm hx hj) 2
  rw [sq_abs] at he
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ a/8)).trans_eq (by ring)

def windows (m : ℕ) (f : ι → ℝ) (j : ℕ) (i : ι) := window j (coordinate m (f i))

omit [Fintype ι] [DecidableEq ι] in
lemma windows_sum {f : ι → ℝ} (hf : ∀ i, |f i| ≤ 2) (m : ℕ) (i : ι) :
    ∑ j ∈ range (4*m+2), windows m f j i ^ 2 = 1 := by
  unfold windows
  have hh := abs_le.mp (hf i)
  apply window_sum
  · exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  unfold coordinate
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hh.2 (Nat.cast_nonneg (α := ℝ) m)]

omit [Fintype ι] [DecidableEq ι] in
lemma windows_control {f : ι → ℝ} (hf : ∀ i, |f i| ≤ 2) (m : ℕ) (i j : ι) :
    ∑ k ∈ range (4*m+2), (windows m f k i - windows m f k j)^2 ≤
      16 * (m:ℝ)^2 * (f i - f j)^2 := by
  have hh (i : ι) : 0 ≤ coordinate m (f i) :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith only [(abs_le.mp (hf i)).1])
  exact (window_change (hh i) (hh j) (4*m)).trans_eq (by unfold coordinate; ring)

def quadratic (A : Matrix ι ι ℝ) (f : ι → ℝ) (a : ℝ) :=
  A + diagonal (fun i => 2 * a * (f i)^2)

def tangentTilt (A : Matrix ι ι ℝ) (f : ι → ℝ) (a u : ℝ) :=
  A + diagonal (fun i => tangentLine a u (f i))

variable {m : ℕ} {a : ℝ} {f : ι → ℝ}

def discrepancy (m : ℕ) (A : Matrix ι ι ℝ) (f : ι → ℝ) (a : ℝ) :=
  quadratic A f a - ∑ j ∈ range (4*m+2),
    sandwich (windows m f j) (tangentTilt A f a (slopeAt m j))

lemma discrepancy_diag (hm : 0 < m) (hf : ∀ i, |f i| ≤ 2) (ha : 0 ≤ a)
    (A : Matrix ι ι ℝ) (i : ι) :
    |discrepancy m A f a i i| ≤ 2*a/m^2 := by
  have he (k : ℕ) : |windows m f k i ^ 2 *
      (2*a*(f i)^2 - tangentLine a (slopeAt m k) (f i))| ≤
      windows m f k i ^ 2 * (2*a/m^2) := by
    by_cases h : windows m f k i = 0
    · simp [h]
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (tangent_close hm (hf i) ha h) (sq_nonneg _)
  have hh := (abs_sum_le_sum_abs ..).trans (sum_le_sum (s := range (4*m+2)) fun k _ => he k)
  rw [← Finset.sum_mul,windows_sum hf,one_mul] at hh
  refine le_trans (le_of_eq ?_) hh
  simp only [discrepancy,quadratic,tangentTilt,Matrix.sub_apply,Matrix.sum_apply,sandwich_apply,
    Matrix.add_apply,diagonal_apply_eq,mul_sub,sum_sub_distrib,← Finset.sum_mul,windows_sum hf]
  have hw (k : ℕ) : windows m f k i * (A i i + tangentLine a (slopeAt m k) (f i)) *
      windows m f k i =
      windows m f k i ^2 * A i i + windows m f k i ^2 * tangentLine a (slopeAt m k) (f i) := by
    ring
  simp only [hw,sum_add_distrib,← Finset.sum_mul,windows_sum hf]
  ring_nf


lemma discrepancy_bound (hm : 0 < m) (hf : ∀ i, |f i| ≤ 2) (ha : 0 ≤ a)
    (A : Matrix ι ι ℝ) (i j : ι) :
    |discrepancy m A f a i j| ≤ (if i = j then 2*a/m^2 else 0) +
      8 * (m:ℝ)^2 * ((f i - f j)^2 * |A i j|) := by
  by_cases h : i = j
  · subst j
    simpa using discrepancy_diag hm hf ha A i
  have he : discrepancy m A f a i j =
      (1 - ∑ k ∈ range (4*m+2), windows m f k i * windows m f k j) * A i j := by
    simp only [discrepancy,quadratic,tangentTilt,Matrix.sub_apply,Matrix.sum_apply,sandwich_apply,
      Matrix.add_apply,diagonal_apply_ne _ h,add_zero,sub_mul,one_mul,Finset.sum_mul]
    exact congrArg (A i j - ·) (sum_congr rfl fun _ _ => mul_right_comm ..)
  rw [he,partition_change (windows_sum hf m),abs_mul,abs_of_nonneg
    (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)),ite_eq_right h,zero_add]
  have hh := mul_le_mul_of_nonneg_right (windows_control hf m i j) (abs_nonneg (A i j))
  linarith only [hh]

theorem quadratic_trace (hA : A.IsSymm) (hm : 0 < m) (hf : ∀ i, |f i| ≤ 2)
    (ha : 0 ≤ a) (hr : ∀ i, ∑ j, (f i - f j) ^ 2 * |A i j| ≤ r)
    {c : ℝ} (hc : ∀ u : ℝ, |u| ≤ 8 → trace (exp (tangentTilt A f a u)) ≤ c) :
    trace (exp (quadratic A f a)) ≤
      Real.exp (2*a/m^2 + 8*(m:ℝ)^2*r) * ((4*(m:ℝ)+2) * c) := by
  have hu : (quadratic A f a).IsSymm := hA.add (isSymm_diagonal _)
  have he (i : ι) : ∑ j, |discrepancy m A f a i j| ≤ 2*a/m^2 + 8*(m:ℝ)^2*r := by
    refine (sum_le_sum fun j _ => discrepancy_bound hm hf ha A i j).trans ?_
    rw [sum_add_distrib,← Finset.mul_sum,sum_ite_eq,ite_eq_left (mem_univ i)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hr i) (by positivity))
  have ht := partition_trial hu (range (4*m+2)) (fun j => tangentTilt A f a (slopeAt m j))
    (fun _ _ => hA.add (isSymm_diagonal _)) (windows m f) (windows_sum hf m) he
  refine ht.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  refine (sum_le_sum fun j _ => hc (slopeAt m j) (slopeAt_range ..)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_range]
  push_cast
  rfl

end
end QM.Finite.HeatTrace
