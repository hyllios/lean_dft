/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Order.Blocks.Field

/-!
# Comparing field response and zero-field magnetization deviations

## Main results

* Probability bounds for macroscopic positive spin at zero field imply
  lower bounds on the response and conversely.
-/

namespace QM.ManyBody.XXZ.Blocks
open QM.ManyBody.Ising Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
noncomputable section

variable {N : ℕ} {β Δ h r c : ℝ}

def weight (β Δ h : ℝ) (a : Basis N) := exp (fieldGen N β Δ h) a a

lemma weight_pos (hb : 0 < β) (Δ h : ℝ) (a : Basis N) : 0 ≤ weight β Δ h a := by
  simpa [weight] using heat_nonneg _ (field_off N hb.le Δ h) (t := 1) zero_le_one a a

lemma volume_pos (N : ℕ) : (0 : ℝ) < (Ising.box N).card := by rw [sites]; positivity

lemma spin_bounds (a : Basis N) :
    -1 / 2 * (Ising.box N).card ≤ totalZ a ∧ totalZ a ≤ 1 / 2 * (Ising.box N).card := by
  have he : (a.val.card : ℝ) ≤ (Ising.box N).card := by
    exact_mod_cast card_le_card (mem_powerset.mp a.property)
  rw [totalZ_count]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) a.val.card]

lemma spin_sum (N : ℕ) (β Δ h : ℝ) :
    ∑ a : Basis N, totalZ a * weight β Δ h a =
      freeMoment N β Δ h * (Ising.box N).card * fieldZ N β Δ h := by
  change _ = (trace (diagonal totalZ * exp (fieldGen N β Δ h)) / fieldZ N β Δ h /
    (Ising.box N).card) * (Ising.box N).card * fieldZ N β Δ h
  rw [div_mul_cancel₀ _ (volume_pos _).ne',
    div_mul_cancel₀ _ (field_pos N β Δ h).ne']
  simp only [Matrix.trace, diag_apply, diagonal_mul, weight, fieldGen]

lemma field_lower (N : ℕ) (hb : 0 < β) (Δ h : ℝ) :
    -1 / 2 ≤ freeMoment N β Δ h := by
  apply le_of_mul_le_mul_right _ (volume_pos N)
  apply le_of_mul_le_mul_right _ (field_pos N β Δ h)
  rw [← spin_sum]
  change _ * (∑ a : Basis N, weight β Δ h a) ≤ _
  rw [Finset.mul_sum]
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (spin_bounds a).1 (weight_pos hb Δ h a)

/-- Probability of a measured mean spin at least r with free boundaries
and zero external field. -/
def upperTail (N : ℕ) (β Δ r : ℝ) :=
  (∑ a : Basis N with r * (Ising.box N).card ≤ totalZ a, weight β Δ 0 a) / fieldZ N β Δ 0

lemma tangent_field (N : ℕ) (β Δ h : ℝ) :
    Real.log (fieldZ N β Δ h) - β * h * (Ising.box N).card * freeMoment N β Δ h ≤
      Real.log (fieldZ N β Δ 0) := by
  let : Nonempty (Basis N) := ⟨plus N⟩
  let v (a : Basis N) := β * h * totalZ a
  have he : fieldGen N β Δ 0 + diagonal v = fieldGen N β Δ h := by
    rw [add_comm]
    exact (field_split N β Δ h).symm
  have ht := log_rows _ _ (field_symm N β Δ 0) (isSymm_diagonal v)
    (by intro i j hij; simp [hij]) v (by intro i; simp [diagonal_apply])
  rw [he] at ht
  have hs : (∑ a : Basis N, v a * exp (fieldGen N β Δ h) a a) =
      β * h * (∑ a : Basis N, totalZ a * weight β Δ h a) := by
    simp only [v, weight, Finset.mul_sum, mul_assoc]
  rw [hs, spin_sum, ← mul_assoc, div_eq_mul_inv] at ht
  change Real.log (fieldZ N β Δ h) - _ * fieldZ N β Δ h * (fieldZ N β Δ h)⁻¹ ≤ _ at ht
  rw [mul_inv_cancel_right₀ (field_pos N β Δ h).ne'] at ht
  unfold fieldZ at *
  linarith only [ht]

/-- A zero-field event of probability at least exp(-cV) gives a spin
lower bound r - c/(βh) after switching on the field. -/
theorem response_of_tail (hb : 0 < β) (hh : 0 < h)
    (he : Real.exp (-c * (Ising.box N).card) ≤ upperTail N β Δ r) :
    r - c / (β * h) ≤ freeMoment N β Δ h := by
  have hu : Real.exp (β * h * (r * (Ising.box N).card)) *
      (∑ a : Basis N with r * (Ising.box N).card ≤ totalZ a, weight β Δ 0 a) ≤
      fieldZ N β Δ h := by
    rw [Finset.mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (filter_subset (fun a : Basis N => r * (Ising.box N).card ≤ totalZ a) univ)
      (fun a _ _ => weight_pos hb Δ h a))
    apply sum_le_sum
    intro a ha
    simp only [weight, diag_apply]
    rw [field_weight β Δ h]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mem_filter.mp ha).2 (by positivity)))
      (weight_pos hb Δ 0 a)
  have ht := (mul_le_mul_of_nonneg_left ((le_div_iff₀ (field_pos N β Δ 0)).mp he)
    (Real.exp_pos _).le).trans hu
  have hl := Real.log_le_log (mul_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _)
    (field_pos N β Δ 0))) ht
  rw [Real.log_mul (by positivity) (mul_pos (Real.exp_pos _) (field_pos _ _ _ _)).ne',
    Real.log_mul (Real.exp_pos _).ne' (field_pos _ _ _ _).ne', Real.log_exp,
    Real.log_exp] at hl
  have hv := volume_pos N
  rw [sub_le_comm, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hv
  linarith only [hl, tangent_field N β Δ h]

private lemma weight_compare (hb : 0 < β) (hh : 0 < h) (Δ : ℝ) (a : Basis N) :
    weight β Δ h a ≤ Real.exp (β * h * (Ising.box N).card / 2) * weight β Δ 0 a ∧
    weight β Δ 0 a ≤ Real.exp (β * h * (Ising.box N).card / 2) * weight β Δ h a := by
  have he : weight β Δ h a = Real.exp (β * h * totalZ a) * weight β Δ 0 a :=
    field_weight β Δ h a
  rw [he, ← mul_assoc, ← Real.exp_add]
  constructor
  · apply mul_le_mul_of_nonneg_right _ (weight_pos hb Δ 0 a)
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left (spin_bounds a).2 (mul_pos hb hh).le]
  · apply le_mul_of_one_le_left (weight_pos hb Δ 0 a)
    apply Real.one_le_exp_iff.mpr
    linarith only [mul_le_mul_of_nonneg_left (spin_bounds a).1 (mul_pos hb hh).le]

theorem response_le_tail (N : ℕ) (hb : 0 < β) (hh : 0 < h) (Δ r : ℝ) :
    freeMoment N β Δ h ≤ r + (1 + |r|) *
      (Real.exp (β * h * (Ising.box N).card) * upperTail N β Δ r) := by
  let V : ℝ := (Ising.box N).card
  let S := univ.filter (fun a : Basis N => r * V ≤ totalZ a)
  let t := β * h * V / 2
  have hv : 0 < V := volume_pos N
  have hz : fieldZ N β Δ 0 ≤ Real.exp t * fieldZ N β Δ h := by
    change (∑ a : Basis N, weight β Δ 0 a) ≤ Real.exp t * ∑ a : Basis N, weight β Δ h a
    rw [Finset.mul_sum]
    exact sum_le_sum fun a _ => (weight_compare hb hh Δ a).2
  have ht : 0 ≤ upperTail N β Δ r :=
    div_nonneg (sum_nonneg fun a _ => weight_pos hb Δ 0 a) (field_pos _ _ _ _).le
  have he : (∑ a ∈ S, weight β Δ h a) ≤
      Real.exp (β * h * V) * upperTail N β Δ r * fieldZ N β Δ h := by
    calc
      _ ≤ Real.exp t * ∑ a ∈ S, weight β Δ 0 a := by
        rw [Finset.mul_sum]
        exact sum_le_sum fun a _ => (weight_compare hb hh Δ a).1
      _ = Real.exp t * (upperTail N β Δ r * fieldZ N β Δ 0) := by
        rw [upperTail, div_mul_cancel₀ _ (field_pos _ _ _ _).ne']
      _ ≤ Real.exp t * (upperTail N β Δ r * (Real.exp t * fieldZ N β Δ h)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz ht) (Real.exp_pos _).le
      _ = _ := by
        rw [show β * h * V = t + t by unfold t; ring, Real.exp_add]
        ring
  have hu : (∑ a : Basis N, totalZ a * weight β Δ h a) ≤
      r * V * fieldZ N β Δ h + (1 + |r|) * V * ∑ a ∈ S, weight β Δ h a := by
    change _ ≤ r * V * (∑ a : Basis N, weight β Δ h a) + _
    unfold S
    rw [sum_filter, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro a _
    split
    · rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ (weight_pos hb Δ h a)
      have hs : totalZ a ≤ 1 / 2 * V := (spin_bounds a).2
      linarith [mul_le_mul_of_nonneg_right (neg_le_abs r) hv.le]
    · rename_i hn
      rw [mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_right (le_of_not_ge hn) (weight_pos hb Δ h a)
  rw [spin_sum] at hu
  apply le_of_mul_le_mul_right _ hv
  apply le_of_mul_le_mul_right _ (field_pos N β Δ h)
  unfold V at *
  linarith only [hu, mul_le_mul_of_nonneg_left he
    (show 0 ≤ (1 + |r|) * (Ising.box N).card by positivity)]

end
end QM.ManyBody.XXZ.Blocks
