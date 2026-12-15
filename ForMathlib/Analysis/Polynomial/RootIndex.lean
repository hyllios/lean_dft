/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import Mathlib.Analysis.Polynomial.SignRight
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Local Cauchy indices for real polynomials

## Main results

* `local_reciprocity` splits a jump between a rational function and its reciprocal.
* `local_add_mul` discards a polynomial summand.
* `local_derivative` counts a distinct root with its test sign, regardless of multiplicity.
-/

noncomputable section

namespace Polynomial.RootIndex

open Filter Topology SignType

/-- Interpret the three signs in the real numbers. -/
def val (s : SignType) : ℝ := s.cast

@[simp] lemma val_zero : val 0 = 0 := rfl
@[simp] lemma val_one : val 1 = 1 := rfl
@[simp] lemma val_neg_one : val (-1) = -1 := rfl

lemma val_mul (s t : SignType) : val (s * t) = val s * val t := by
  cases s <;> cases t <;> norm_num [val, SignType.cast]

/-- Sign on a punctured left neighborhood. -/
def leftSign (x : ℝ) (p : ℝ[X]) := signRight (-x) (p.comp (-X))

lemma eventually_left (x : ℝ) (p : ℝ[X]) :
    ∀ᶠ y in 𝓝[<] x, sign (p.eval y) = leftSign x p := by
  filter_upwards [tendsto_neg_nhdsLT.eventually
    (eventually_sign_eq_signRight (-x) (p.comp (-X)))] with y hy
  simpa [leftSign, eval_comp] using hy

lemma left_mul (x : ℝ) (p q : ℝ[X]) :
    leftSign x (p * q) = leftSign x p * leftSign x q := by
  simp only [leftSign, mul_comp, signRight_mul]

lemma left_regular {x : ℝ} {p : ℝ[X]} (h : p.eval x ≠ 0) :
    leftSign x p = sign (p.eval x) := by
  unfold leftSign
  rw [signRight_of_eval_ne_zero]
  · simp [eval_comp]
  · simpa [eval_comp] using h

/-- Change of sign from the left to the right of a point. -/
def jump (x : ℝ) (p : ℝ[X]) : ℝ := val (signRight x p) - val (leftSign x p)

lemma jump_regular {x : ℝ} {p : ℝ[X]} (h : p.eval x ≠ 0) : jump x p = 0 := by
  rw [jump, left_regular h, signRight_of_eval_ne_zero h, sub_self]

@[simp] lemma jump_zero (x : ℝ) : jump x 0 = 0 := by
  simp [jump, leftSign]

private lemma left_linear (x : ℝ) : leftSign x (X - C x) = -1 := by
  obtain ⟨y, hy, h⟩ := ((eventually_left x (X - C x)).and self_mem_nhdsWithin).exists
  rw [← hy, sign_eq_neg_one_iff, eval_sub, eval_X, eval_C]
  exact sub_neg.mpr h

private lemma right_linear (x : ℝ) : signRight x (X - C x) = 1 := by
  simpa using signRight_X_sub_C_pow x 1

private lemma jump_cancel (x : ℝ) (p q : ℝ[X]) :
    jump x ((X - C x) * p * ((X - C x) * q)) = jump x (p * q) := by
  simp [jump, signRight_mul, right_linear, left_mul, left_linear]

private lemma smaller {p : ℝ[X]} {x : ℝ} (hp : p ≠ 0) (hx : p.eval x = 0) :
    (p /ₘ (X - C x)).natDegree < p.natDegree := by
  rw [natDegree_divByMonic p (monic_X_sub_C _), natDegree_X_sub_C]
  have h : p.natDegree ≠ 0 := by
    intro he
    have hc := eq_C_of_natDegree_eq_zero he
    rw [hc, eval_C] at hx
    exact hp (by rw [hc, hx, map_zero])
  omega

/-- Twice the signed local Cauchy index of q/p. Strip common linear factors first. -/
def localIndex (x : ℝ) (p q : ℝ[X]) : ℝ :=
  if hp : p = 0 then 0
  else if hx : p.eval x = 0 then
    if q.eval x = 0 then localIndex x (p /ₘ (X - C x)) (q /ₘ (X - C x))
    else jump x (p * q)
  else 0
termination_by p.natDegree
decreasing_by exact smaller hp hx

@[simp] lemma local_zero_left (x : ℝ) (q : ℝ[X]) : localIndex x 0 q = 0 := by
  rw [localIndex, dite_eq_left rfl]

lemma local_regular {x : ℝ} {p : ℝ[X]} (h : p.eval x ≠ 0) (q : ℝ[X]) :
    localIndex x p q = 0 := by
  have hp : p ≠ 0 := by rintro rfl; simp at h
  rw [localIndex, dite_eq_right hp, dite_eq_right h]

lemma local_cancel (x : ℝ) (p q : ℝ[X]) :
    localIndex x ((X - C x) * p) ((X - C x) * q) = localIndex x p q := by
  by_cases hp : p = 0
  · simp [hp]
  rw [localIndex, dite_eq_right (mul_ne_zero (X_sub_C_ne_zero _) hp),
    dite_eq_left (by simp),
    ite_eq_left (by simp), mul_divByMonic_cancel_left _ (monic_X_sub_C _),
    mul_divByMonic_cancel_left _ (monic_X_sub_C _)]

private lemma factor_induction (x : ℝ) (P : ℝ[X] → Prop)
    (hz : P 0) (hr : ∀ p : ℝ[X], p.eval x ≠ 0 → P p)
    (hs : ∀ p : ℝ[X], p ≠ 0 → P p → P ((X - C x) * p)) (p : ℝ[X]) : P p := by
  by_cases hp : p = 0
  · exact hp.symm ▸ hz
  by_cases hx : p.eval x = 0
  · obtain ⟨r, rfl⟩ := dvd_iff_isRoot.mpr (IsRoot.def.mpr hx)
    apply hs r (right_ne_zero_of_mul hp)
    exact factor_induction x P hz hr hs r
  exact hr p hx
termination_by p.natDegree
decreasing_by
  subst p
  rw [natDegree_mul (X_sub_C_ne_zero _) (right_ne_zero_of_mul hp), natDegree_X_sub_C]
  omega

@[simp] lemma local_zero_right (x : ℝ) (p : ℝ[X]) : localIndex x p 0 = 0 := by
  induction p using factor_induction x with
  | hz => simp
  | hr p hp => exact local_regular hp _
  | hs p _ ih => simpa [ih] using local_cancel x p 0

private lemma pole {x : ℝ} {p q : ℝ[X]} (hp : p.eval x = 0) (hq : q.eval x ≠ 0) :
    localIndex x p q = jump x (p * q) := by
  by_cases h : p = 0
  · simp [h]
  rw [localIndex, dite_eq_right h, dite_eq_left hp, ite_eq_right hq]

theorem local_reciprocity (x : ℝ) (p q : ℝ[X]) :
    localIndex x p q + localIndex x q p = jump x (p * q) := by
  induction p using factor_induction x generalizing q with
  | hz => simp
  | hr p hp =>
    rw [local_regular hp, zero_add]
    by_cases hq : q.eval x = 0
    · rw [pole hq hp, mul_comm]
    rw [local_regular hq, jump_regular (by rw [eval_mul]; exact mul_ne_zero hp hq)]
  | hs p _ ih =>
    by_cases hq : q.eval x = 0
    · obtain ⟨r, rfl⟩ := dvd_iff_isRoot.mpr (IsRoot.def.mpr hq)
      rw [local_cancel, local_cancel, jump_cancel]
      exact ih r
    rw [local_regular hq, add_zero, pole (by simp) hq]

theorem local_add_mul (x : ℝ) (p q k : ℝ[X]) :
    localIndex x p (q + p * k) = localIndex x p q := by
  induction p using factor_induction x generalizing q with
  | hz => simp
  | hr p hp => rw [local_regular hp, local_regular hp]
  | hs p _ ih =>
    by_cases hq : q.eval x = 0
    · obtain ⟨r, rfl⟩ := dvd_iff_isRoot.mpr (IsRoot.def.mpr hq)
      rw [mul_assoc (X - C x) p, ← mul_add, local_cancel, local_cancel, ih]
    have he : (q + (X - C x) * p * k).eval x = q.eval x := by simp
    have hu := he.trans_ne hq
    rw [pole (by simp) hu, pole (by simp) hq, jump, jump, signRight_mul, left_mul,
      signRight_mul x _ q, left_mul x _ q, left_regular hu, left_regular hq,
      signRight_of_eval_ne_zero hu, signRight_of_eval_ne_zero hq, he]

private lemma local_log (x : ℝ) (p q : ℝ[X]) (hp : p ≠ 0) (a : ℝ) (ha : 0 < a) :
    localIndex x ((X - C x) * p) ((C a * p + (X - C x) * derivative p) * q) =
      2 * val (sign (q.eval x)) := by
  induction p using factor_induction x generalizing a with
  | hz => contradiction
  | hr p hr =>
    by_cases hq : q.eval x = 0
    · obtain ⟨r, rfl⟩ := dvd_iff_isRoot.mpr (IsRoot.def.mpr hq)
      rw [mul_left_comm _ (X - C x), local_cancel, local_regular hr]
      simp
    have hu : ((C a * p + (X - C x) * derivative p) * q).eval x ≠ 0 := by
      simp [hr, ha.ne', hq]
    rw [pole (by simp) hu, jump, signRight_mul, left_mul,
      signRight_of_eval_ne_zero hu, left_regular hu, signRight_mul, left_mul,
      signRight_of_eval_ne_zero hr, left_regular hr, right_linear, left_linear]
    simp only [eval_mul, eval_add, eval_C, eval_sub, eval_X, sub_self, zero_mul,
      add_zero, sign_mul, sign_eq_one_iff.mpr ha, one_mul, val_mul, val_neg_one]
    rcases lt_or_gt_of_ne hr with h | h
    · rw [sign_eq_neg_one_iff.mpr h, val_neg_one]
      ring
    · rw [sign_eq_one_iff.mpr h, val_one]
      ring
  | hs p hne ih =>
    have he : (C a * ((X - C x) * p) + (X - C x) * derivative ((X - C x) * p)) * q =
        (X - C x) * ((C (a + 1) * p + (X - C x) * derivative p) * q) := by
      rw [derivative_mul, derivative_sub, derivative_X, derivative_C, map_add, map_one]
      ring
    rw [he, local_cancel]
    exact ih hne _ (by linarith)

/-- A multiple root contributes the same signed count as a simple root. -/
theorem local_derivative (x : ℝ) (p q : ℝ[X]) (hp : p ≠ 0) (hx : p.eval x = 0) :
    localIndex x p (derivative p * q) = 2 * val (sign (q.eval x)) := by
  obtain ⟨r, rfl⟩ := dvd_iff_isRoot.mpr (IsRoot.def.mpr hx)
  simpa [derivative_mul] using local_log x r q (right_ne_zero_of_mul hp) 1 one_pos

end Polynomial.RootIndex
