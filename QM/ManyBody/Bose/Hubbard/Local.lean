/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.ManyBody.Bose.Hubbard.Depletion

/-!
# One Bose--Hubbard site with occupation cutoff at least two

## Main results

* `number` verifies the compressed number operator.
* `first_raise` and `second_raise` compute the two vacuum transitions.
-/

noncomputable section

namespace QM.ManyBody.Bose.Hubbard

open Matrix Filter Topology Real
open scoped ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Level (k : ℕ) := Fin (k + 3)

def ladder (k : ℕ) : Op (Level k) := fun i j ↦
  if i.val + 1 = j.val then (√(j.val : ℝ) : ℂ) else 0

def potential (k : ℕ) (U μ : ℝ) : Op (Level k) :=
  diagonal fun i ↦ ((U * i.val * (i.val - 1 : ℝ) / 2 - μ * i.val : ℝ) : ℂ)

def row {k : ℕ} (j : Level k) (v : ℝ) : Op (Level k) := single 0 j (v : ℂ)

def empty (k : ℕ) := row (0 : Level k) 1
def first (k : ℕ) := row (⟨1, by omega⟩ : Level k) 1
def second (k : ℕ) := row (⟨2, by omega⟩ : Level k) √2

variable {k : ℕ}

lemma number (k : ℕ) : (ladder k)ᴴ * ladder k = diagonal fun i ↦ (i.val : ℂ) := by
  ext i j
  rw [Matrix.mul_apply, diagonal_apply]
  by_cases e : i = j
  · subst j
    rw [ite_eq_left rfl]
    by_cases hz : i.val = 0
    · simp [conjTranspose_apply, ladder, hz]
    let m : Level k := ⟨i.val - 1, by omega⟩
    rw [Finset.sum_eq_single m]
    · have h : m.val + 1 = i.val := by simp [m]; omega
      simp [conjTranspose_apply, ladder, h, ← Complex.ofReal_mul, Real.mul_self_sqrt]
    · intro l _ hl
      have h : l.val + 1 ≠ i.val := by
        intro he
        exact hl (Fin.ext (by simp [m]; omega))
      simp [ladder, h]
    · simp
  rw [ite_eq_right e]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hi : l.val + 1 = i.val
  · have hj : l.val + 1 ≠ j.val := fun hj ↦ e (Fin.ext (hi.symm.trans hj))
    simp [ladder, hj]
  simp [conjTranspose_apply, ladder, hi]

lemma row_bound (j : Level k) {v : ℝ} (hv : v ^ 2 ≤ 4) : Transition (row j v) := by
  refine ⟨v ^ 2, ?_, hv⟩
  rw [row, conjTranspose_single, single_mul_single_same, single_mul_single_same, smul_single]
  simp [Complex.real_smul, sq]

lemma row_lower (j : Level k) (v : ℝ) : ladder k * row j v = 0 := by
  ext i l
  by_cases h : l = j
  · subst l
    simp [row, mul_single_apply_same, ladder]
  · exact mul_single_apply_of_ne _ _ _ _ _ h _

lemma row_diag (j : Level k) (v U μ : ℝ) :
    row j v * potential k U μ - potential k U μ * row j v =
      (U * j.val * (j.val - 1 : ℝ) / 2 - μ * j.val) • row j v := by
  ext i l
  rw [potential, Matrix.sub_apply, mul_diagonal, diagonal_mul, Matrix.smul_apply, row, single_apply]
  split
  next h =>
    obtain ⟨rfl, rfl⟩ := h
    simp [Complex.real_smul, mul_comm]
  next => simp

private lemma row_ext {i j : Level k} {a b : ℝ} (M : Op (Level k))
    (h : ∀ l, (a : ℂ) * M i l = if j = l then (b : ℂ) else 0) :
    row i a * M = row j b := by
  ext x y
  by_cases hx : x = 0
  · subst x
    simpa [row, single_mul_apply_same, single_apply] using h y
  · rw [row, single_mul_apply_of_ne _ _ _ _ _ hx]
    simp [row, Ne.symm hx]

lemma first_step (k : ℕ) : empty k * ladder k = first k := by
  refine row_ext _ fun l ↦ ?_
  simp [ladder, Fin.ext_iff]
  split <;> simp_all

lemma second_step (k : ℕ) : first k * ladder k = second k := by
  refine row_ext _ fun l ↦ ?_
  by_cases h : l.val = 2
  · simp [ladder, Fin.ext_iff, h]
  · have hh : 2 ≠ l.val := Ne.symm h
    simp [ladder, Fin.ext_iff, hh]

lemma first_raise (k : ℕ) : first k * (ladder k)ᴴ = (1 : ℝ) • empty k := by
  rw [one_smul]
  refine row_ext _ fun l ↦ ?_
  simp only [conjTranspose_apply, ladder, Fin.ext_iff, Fin.val_zero, Nat.cast_one,
    Real.sqrt_one, Complex.ofReal_one, one_mul]
  split <;> split <;> simp <;> omega

lemma second_raise (k : ℕ) : second k * (ladder k)ᴴ = (2 : ℝ) • first k := by
  have he : (2 : ℝ) • first k = row (⟨1, by omega⟩ : Level k) 2 := by
    simp [first, row, smul_single, Complex.real_smul]
  rw [he]
  refine row_ext _ fun l ↦ ?_
  simp [conjTranspose_apply, ladder, Fin.ext_iff]
  split <;> simp_all [← Complex.ofReal_mul, Real.mul_self_sqrt]
  omega

end QM.ManyBody.Bose.Hubbard
