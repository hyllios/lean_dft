/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Bose.Domain

/-!
# Single-mode squeezed vacuum

## Main results

* `exists_vacuum` constructs a normalized solution in the common ladder domain.
* `unique_vacuum` proves uniqueness up to a scalar of norm one.
* `vacuum_data` computes the amplitude and depletion.
-/

namespace QM.ManyBody.BoseMode.Squeezing

open scoped InnerProductSpace ComplexConjugate
noncomputable section

/-- The even solution with initial coefficient one. -/
def coeff (t : ℝ) : ℕ → ℂ
  | 0 => 1
  | 1 => 0
  | n + 2 => ((t : ℂ) * Real.sqrt (↑n + 1) * coeff t n) / Real.sqrt (↑n + 2)

variable {t : ℝ} (ht : 0 ≤ t) (hl : t < 1)

private lemma recursion (t : ℝ) (n : ℕ) :
    (Real.sqrt (↑n + 2) : ℂ) * coeff t (n + 2) =
      (t : ℂ) * Real.sqrt (↑n + 1) * coeff t n := by
  rw [coeff, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos_of_pos (by positivity)).ne')]

private lemma solves (t : ℝ) : lower 0 (coeff t) = (t : ℂ) • raise 0 (coeff t) := by
  funext n
  cases n with
  | zero => simp [lower, raise, coeff]
  | succ n =>
    simp only [lower, raise, Pi.smul_apply, smul_eq_mul, Nat.cast_succ, Nat.succ_sub_one,
      map_zero, zero_mul, zero_add]
    rw [show (n : ℝ) + 1 + 1 = n + 2 by ring, ← mul_assoc]
    exact recursion t n

include ht in
lemma majorize (n : ℕ) : ‖coeff t n‖ ^ 2 ≤ t ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [coeff]
  | one => simpa [coeff] using ht
  | more n h _ =>
    have he := congrArg (fun z : ℂ => ‖z‖ ^ 2) (recursion t n)
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by positivity :
      0 ≤ (n : ℝ) + 2), Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) + 1)] at he
    rw [pow_add]
    apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < n + 2)
    rw [he]
    calc
      _ ≤ t ^ 2 * (n + 1 : ℝ) * t ^ n := mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ _ := by nlinarith [show 0 ≤ t ^ 2 * t ^ n by positivity]

private lemma mem_two {u : ℕ → ℂ} (h : Summable fun n => ‖u n‖ ^ 2) : Memℓp u 2 := by
  apply (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mpr
  simpa using h

include ht hl in
private lemma coeff_mem : Memℓp (coeff t) 2 :=
  mem_two (.of_nonneg_of_le (fun _ => sq_nonneg _) (majorize ht)
    (summable_geometric_of_lt_one ht hl))

include ht hl in
private lemma raise_mem : Memℓp (raise 0 (coeff t)) 2 := by
  apply mem_two
  apply (summable_nat_add_iff 1).mp
  have hs : Summable (fun n : ℕ => (n : ℝ) * t ^ n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖t‖ < 1 by simpa [Real.norm_of_nonneg ht] using hl)
  refine .of_nonneg_of_le (fun _ => sq_nonneg _) ?_ (hs.add (summable_geometric_of_lt_one ht hl))
  intro n
  simp only [raise, map_zero, zero_mul, zero_add, Nat.add_sub_cancel, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by positivity :
      0 ≤ (n : ℝ) + 1), Nat.cast_add, Nat.cast_one]
  simpa [add_mul] using mul_le_mul_of_nonneg_left (majorize ht n)
    (by positivity : 0 ≤ (n : ℝ) + 1)

include ht hl in
/-- The unnormalized even solution and both ladder images lie in the common domain. -/
theorem coeff_actions :
    ∃ x z : Ladder, (∀ n, x n = coeff t n) ∧ Actions x ((t : ℂ) • z) z :=
  ⟨⟨_, coeff_mem ht hl⟩, ⟨_, raise_mem ht hl⟩, fun _ ↦ rfl, solves t, rfl⟩

include ht hl in
theorem exists_vacuum :
    ∃ x z : Ladder, ‖x‖ = 1 ∧ Actions x ((t : ℂ) • z) z := by
  let x : Ladder := ⟨_, coeff_mem ht hl⟩
  let z : Ladder := ⟨_, raise_mem ht hl⟩
  have hn : x ≠ 0 := by
    intro he
    have hc : coeff t 0 = 0 := congrArg (fun v : Ladder => v 0) he
    simp [coeff] at hc
  have hx : Actions x ((t : ℂ) • z) z := ⟨solves t, rfl⟩
  let u := (‖x‖ : ℂ)⁻¹
  refine ⟨u • x, u • z, norm_smul_inv_norm (𝕜 := ℂ) hn, ?_⟩
  rw [smul_comm (t : ℂ) u]
  exact hx.smul u

variable {x y z w : Ladder}

lemma determine (h : Actions x ((t : ℂ) • z) z) (n : ℕ) :
    x n = x 0 * coeff t n := by
  have hr (m : ℕ) := h.lower_entry m
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, h.raise_entry] at hr
  induction n using Nat.twoStepInduction with
  | zero => simp [coeff]
  | one => simpa [coeff] using (hr 0).symm
  | more n h _ =>
    have he := hr (n + 1)
    rw [Nat.add_sub_cancel, h, Nat.cast_add, Nat.cast_one,
      show (n : ℝ) + 1 + 1 = n + 2 by ring] at he
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos_of_pos (by positivity : 0 < (n : ℝ) + 2)).ne')
    rw [← he, mul_left_comm _ (x 0) (coeff t (n + 2)), recursion]
    ring

private lemma first_ne (h : Actions x ((t : ℂ) • z) z) (hx : ‖x‖ = 1) : x 0 ≠ 0 := by
  intro he
  have hz : x = 0 := by
    apply lp.ext
    funext n
    rw [determine h n, he, zero_mul]
    rfl
  simp [hz] at hx

theorem unique_vacuum (h : Actions x ((t : ℂ) • z) z) (hx : ‖x‖ = 1)
    (k : Actions y ((t : ℂ) • w) w) (hy : ‖y‖ = 1) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ y = u • x := by
  have hu : y = (y 0 / x 0) • x := by
    apply lp.ext
    funext n
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, determine k n, determine h n,
      ← mul_assoc, div_mul_cancel₀ _ (first_ne h hx)]
  exact ⟨_, by simpa only [norm_smul, hx, mul_one, hy] using congrArg norm hu.symm, hu⟩

include ht hl in
theorem vacuum_data (h : Actions x ((t : ℂ) • z) z) (hx : ‖x‖ = 1) :
    ⟪x, (t : ℂ) • z⟫_ℂ = 0 ∧ ‖(t : ℂ) • z‖ ^ 2 = t ^ 2 / (1 - t ^ 2) := by
  have hn : ‖(t : ℂ)‖ = t := by simp [Real.norm_of_nonneg ht]
  constructor
  · rw [← h.adjoint h]
    have he := congrArg norm (h.adjoint h)
    rw [inner_smul_right, norm_mul, hn, ← inner_conj_symm x z, RCLike.norm_conj] at he
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg ⟪z, x⟫_ℂ]
  have he := h.norm_identity
  rw [norm_smul, hn, mul_pow, hx, one_pow] at he
  rw [norm_smul, hn, mul_pow, eq_div_iff (by nlinarith : 1 - t ^ 2 ≠ 0)]
  linear_combination t ^ 2 * he

end
end QM.ManyBody.BoseMode.Squeezing
