/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.LinearCombination

/-!
# Displaced number basis of a Bose mode

Work with matrix elements on the entire number ladder. The banded matrices
act coefficientwise on sequences. Each row has only finitely many terms.
The displaced number representation is the starting point.

## Main results

* `diagonal` evaluates the Hamiltonian with a linear source.
* `thermal_sums` computes the normalized amplitude and density by summing
  over all number states.
-/

namespace QM.ManyBody.BoseMode

open scoped ComplexConjugate
noncomputable section

/-- Number basis vector in displaced coordinates. -/
def ket (m : ℕ) : ℕ → ℂ := Pi.single m 1

/-- Annihilation matrix in the basis displaced by `φ`. -/
def lower (φ : ℂ) (x : ℕ → ℂ) (n : ℕ) : ℂ :=
  φ * x n + (Real.sqrt (↑n + 1) : ℂ) * x (n + 1)

/-- Creation matrix. The coefficient from below vanishes at level zero. -/
def raise (φ : ℂ) (x : ℕ → ℂ) (n : ℕ) : ℂ :=
  conj φ * x n + (Real.sqrt n : ℂ) * x (n - 1)

/-- Number operator in the original mode. -/
def number (φ : ℂ) (x : ℕ → ℂ) := raise φ (lower φ x)

/-- Original oscillator with complex linear source `η`. -/
def ham (ε : ℝ) (η φ : ℂ) (x : ℕ → ℂ) (n : ℕ) :=
  ε * number φ x n - η * raise φ x n - conj η * lower φ x n

/-- Energies with the constant from completing the square retained. -/
def level (ε : ℝ) (φ : ℂ) (n : ℕ) := ε * (n - ‖φ‖ ^ 2)

lemma adjoint_entry (φ : ℂ) (m n : ℕ) :
    raise φ (ket m) n = conj (lower φ (ket n) m) := by
  cases n with
  | zero =>
    simp [raise, lower, ket, Pi.single_apply, eq_comm, apply_ite]
    split <;> simp_all
  | succ n =>
    by_cases h : m = n
    · subst m; simp [raise, lower, ket]
    simp [h, raise, lower, ket, Pi.single_apply, eq_comm, apply_ite]
    split <;> simp_all

private lemma radical (n : ℕ) : (Real.sqrt n : ℂ) ^ 2 = n := by
  exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)

private lemma radical_succ (n : ℕ) : (Real.sqrt (↑n + 1) : ℂ) ^ 2 = n + 1 := by
  simpa using radical (n + 1)

lemma commutator (φ : ℂ) (x : ℕ → ℂ) (n : ℕ) :
    lower φ (raise φ x) n - number φ x n = x n := by
  unfold number lower raise
  cases n with
  | zero =>
    norm_num
    ring
  | succ n =>
    simp only [Nat.succ_sub_one, Nat.cast_succ]
    have h := radical_succ (n + 1)
    push_cast at h
    linear_combination x (n + 1) * h - x (n + 1) * radical_succ n

lemma lower_diag (φ : ℂ) (m : ℕ) : lower φ (ket m) m = φ := by
  simp [lower, ket]

lemma number_diag (φ : ℂ) (m : ℕ) :
    number φ (ket m) m = (‖φ‖ ^ 2 + (m : ℝ) : ℝ) := by
  rw [number, raise, lower_diag, mul_comm (conj φ), Complex.mul_conj, Complex.sq_norm]
  cases m with
  | zero => simp
  | succ m =>
    simpa [lower, ket, sq] using radical_succ m

/-- Completing the square gives an exact identity in every row. -/
theorem diagonal (ε : ℝ) (φ : ℂ) (x : ℕ → ℂ) (n : ℕ) :
    ham ε (ε * φ) φ x n = (level ε φ n : ℂ) * x n := by
  unfold ham number raise lower level
  rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.sq_norm, ← Complex.mul_conj]
  cases n with
  | zero => simp; ring
  | succ n =>
    simp only [Nat.succ_sub_one, Nat.cast_succ, map_mul, Complex.conj_ofReal,
      Complex.ofReal_add, Complex.ofReal_one]
    linear_combination (ε : ℂ) * x (n + 1) * radical_succ n

lemma strict_levels {ε : ℝ} (hε : 0 < ε) (φ : ℂ) : StrictMono (level ε φ) := by
  intro i j hij
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right (Nat.cast_lt.mpr hij) _) hε

theorem ground_data (φ : ℂ) :
    lower φ (ket 0) 0 = φ ∧ (number φ (ket 0) 0).re = ‖φ‖ ^ 2 := by
  exact ⟨lower_diag _ _, by rw [number_diag, Complex.ofReal_re, Nat.cast_zero, add_zero]⟩

/-- Relative Boltzmann weight of level one. -/
def ratio (β ε : ℝ) := Real.exp (-(β * ε))

/-- The probability of a displaced number state. -/
def weight (β ε : ℝ) (m : ℕ) := (1 - ratio β ε) * ratio β ε ^ m

/-- Thermal particles above the coherent contribution. -/
def depletion (β ε : ℝ) := (Real.exp (β * ε) - 1)⁻¹

variable {β ε : ℝ}

open Filter Topology

lemma depletion_den_pos {x : ℝ} (hb : 0 < β) (hx : 0 < x) : 0 < Real.exp (β * x) - 1 :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hb hx))

lemma depletion_lt {x y : ℝ} (hb : 0 < β) (hx : 0 < x) (hxy : x < y) :
    depletion β y < depletion β x :=
  (inv_lt_inv₀ (depletion_den_pos hb (hx.trans hxy)) (depletion_den_pos hb hx)).mpr
    (sub_lt_sub_right (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hxy hb)) _)

lemma depletion_decay (hb : 0 < β) : Tendsto (depletion β) atTop (𝓝 0) := by
  have ht : Tendsto (fun ε : ℝ => Real.exp (β * ε) - 1) atTop atTop := by
    have hh := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hb)
    apply tendsto_atTop.2
    intro b
    filter_upwards [hh.eventually (eventually_ge_atTop (b + 1))] with ε he
    exact le_sub_iff_add_le.mpr he
  exact ht.inv_tendsto_atTop

lemma depletion_pole (hb : 0 < β) : Tendsto (depletion β) (𝓝[>] 0) atTop := by
  refine tendsto_inv_nhdsGT_zero.comp (f := fun x => Real.exp (β * x) - 1) ?_
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : Continuous (fun x => Real.exp (β * x) - 1) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact depletion_den_pos hb hx

lemma ratio_lt (hb : 0 < β) (he : 0 < ε) : ratio β ε < 1 :=
  Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hb he))

lemma weight_pos (hb : 0 < β) (he : 0 < ε) (m : ℕ) : 0 < weight β ε m :=
  mul_pos (sub_pos.mpr (ratio_lt hb he)) (pow_pos (Real.exp_pos _) m)

lemma relative (β ε : ℝ) (φ : ℂ) (m : ℕ) :
    Real.exp (-β * (level ε φ m - level ε φ 0)) = ratio β ε ^ m := by
  rw [ratio, ← Real.exp_nat_mul]
  congr 1
  unfold level
  push_cast
  ring

theorem partition (hb : 0 < β) (he : 0 < ε) (φ : ℂ) :
    HasSum (fun m => Real.exp (-β * (level ε φ m - level ε φ 0)))
      (1 - ratio β ε)⁻¹ := by
  simp_rw [relative]
  exact hasSum_geometric_of_lt_one (Real.exp_pos _).le (ratio_lt hb he)

lemma normalized (hb : 0 < β) (he : 0 < ε) : HasSum (weight β ε) 1 := by
  have hh := (hasSum_geometric_of_lt_one (show 0 ≤ ratio β ε from (Real.exp_pos _).le)
    (ratio_lt hb he)).mul_left (1 - ratio β ε)
  rwa [mul_inv_cancel₀ (sub_pos.mpr (ratio_lt hb he)).ne'] at hh

lemma mean_number (hb : 0 < β) (he : 0 < ε) :
    HasSum (fun m : ℕ => weight β ε m * m) (depletion β ε) := by
  have hr : ‖ratio β ε‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (show 0 < ratio β ε from Real.exp_pos _)]
    exact ratio_lt hb he
  have hh := (hasSum_coe_mul_geometric_of_norm_lt_one hr).mul_left (1 - ratio β ε)
  have heq : (1 - ratio β ε) * (ratio β ε / (1 - ratio β ε) ^ 2) = depletion β ε := by
    have h₁ := (sub_pos.mpr (ratio_lt hb he)).ne'
    have h₂ := (Real.exp_pos (β * ε)).ne'
    have h₃ := (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hb he))).ne'
    calc
      _ = ratio β ε / (1 - ratio β ε) := by field_simp
      _ = _ := by
        rw [ratio, Real.exp_neg, depletion]
        field_simp
  rw [heq] at hh
  apply hh.congr_fun
  intro m
  unfold weight
  ring

/-- The two Griffin variables are normalized Gibbs averages over the whole ladder. -/
theorem thermal_sums (hb : 0 < β) (he : 0 < ε) (φ : ℂ) :
    HasSum (fun m => weight β ε m • lower φ (ket m) m) φ ∧
    HasSum (fun m => weight β ε m * (number φ (ket m) m).re)
      (‖φ‖ ^ 2 + depletion β ε) := by
  constructor
  · simp_rw [lower_diag]
    simpa using (normalized hb he).smul_const φ
  · have hh := ((normalized hb he).mul_right (‖φ‖ ^ 2)).add (mean_number hb he)
    rw [one_mul] at hh
    exact hh.congr_fun fun m => by rw [number_diag, Complex.ofReal_re, mul_add]

end

end QM.ManyBody.BoseMode
