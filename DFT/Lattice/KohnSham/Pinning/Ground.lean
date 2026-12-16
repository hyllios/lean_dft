/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.KohnSham.Pinning.Criterion

/-!
# Ground states with pinned occupations

Shift by the restricted minimum. A diagonal field which is zero
on the selected face can protect its ground states precisely
when all restricted minimizers already satisfy the full eigenvalue
equation.

## Main results

* `protect` characterizes finite fields preserving the restricted minimum.
* `eventual_ground` describes all ground vectors beyond the threshold.
-/

namespace DFT.Lattice.KohnSham.Pinning

noncomputable section
open Matrix QM.Finite DFT.Lattice.HK

variable {C : Type*} [Fintype C] [DecidableEq C]
variable {H : Matrix C C ℝ} {w : C → ℝ} {x : C → ℝ} {a E : ℝ}

structure Restricted (H : Matrix C C ℝ) (w : C → ℝ) (E : ℝ) : Prop where
  lower : ∀ x, Allowed w x → E * (x ⬝ᵥ x) ≤ qf H x
  attained : ∃ x, x ≠ 0 ∧ Allowed w x ∧ qf H x = E * (x ⬝ᵥ x)

def NoLeakage (H : Matrix C C ℝ) (w : C → ℝ) (E : ℝ) :=
  ∀ x, Allowed w x → qf H x = E * (x ⬝ᵥ x) → H *ᵥ x = E • x

def shift (H : Matrix C C ℝ) (E : ℝ) := H - E • (1 : Matrix C C ℝ)

lemma shift_form (H : Matrix C C ℝ) (E : ℝ) (x : C → ℝ) :
    qf (shift H E) x = qf H x - E * (x ⬝ᵥ x) := by
  rw [shift,qf,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul]
  rfl

lemma shift_penalty_form (H : Matrix C C ℝ) (w : C → ℝ) (E a : ℝ) (x : C → ℝ) :
    qf (shift H E + a • diagonal w) x =
      qf (H + a • diagonal w) x - E * (x ⬝ᵥ x) := by
  rw [form,form,shift_form]
  ring

theorem protect (hH : H.IsSymm) (hw : ∀ i, 0 ≤ w i) (h : Restricted H w E) :
    (∃ a : ℝ, 0 ≤ a ∧ ∀ x, E * (x ⬝ᵥ x) ≤ qf (H + a • diagonal w) x) ↔
      NoLeakage H w E := by
  have hh : (shift H E).IsSymm := hH.sub (isSymm_one.smul E)
  have hl : ∀ x, Allowed w x → 0 ≤ qf (shift H E) x :=
    fun x hx => by rw [shift_form]; exact sub_nonneg.mpr (h.lower x hx)
  have he := criterion hh hw hl
  simp only [shift_penalty_form,sub_nonneg,Decoupled,shift_form,sub_eq_zero] at he
  rw [he]
  simp only [shift,NoLeakage,sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero]

omit [DecidableEq C] in
lemma ground_exact (H : Matrix C C ℝ) (hl : ∀ y, E * (y ⬝ᵥ y) ≤ qf H y)
    (hy : ∃ y, y ≠ 0 ∧ qf H y = E * (y ⬝ᵥ y)) (x : C → ℝ) :
    IsGroundState H x ↔ x ≠ 0 ∧ qf H x = E * (x ⬝ᵥ x) := by
  have hn (z : C → ℝ) : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  constructor
  · intro hx
    obtain ⟨y,hp,he⟩ := hy
    have hh := hx.2 y
    rw [he,mul_right_comm E] at hh
    have hpos : 0 < y ⬝ᵥ y := lt_of_le_of_ne (hn _) fun h0 =>
      hp (dotProduct_self_eq_zero.mp h0.symm)
    exact ⟨hx.1,le_antisymm (le_of_mul_le_mul_right hh hpos) (hl x)⟩
  rintro ⟨hp,he⟩
  refine ⟨hp,fun z => ?_⟩
  rw [he,mul_right_comm E]
  exact mul_le_mul_of_nonneg_right (hl z) (hn _)

theorem eventual_ground (hH : H.IsSymm) (hw : ∀ i, 0 ≤ w i) (h : Restricted H w E)
    (hd : NoLeakage H w E) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ b > B, ∀ x, IsGroundState (H + b • diagonal w) x ↔
      x ≠ 0 ∧ Allowed w x ∧ qf H x = E * (x ⬝ᵥ x) := by
  obtain ⟨B,hB,hl⟩ := (protect hH hw h).mpr hd
  refine ⟨B,hB,fun b hb x => ?_⟩
  have ha (y : C → ℝ) : 0 ≤ qf (shift H E + B • diagonal w) y := by
    rw [shift_penalty_form]
    exact sub_nonneg.mpr (hl y)
  have he := strict_penalty hw ha hb
  simp only [shift_penalty_form,shift_form,sub_nonneg,sub_eq_zero] at he
  obtain ⟨y,hy,hp,hq⟩ := h.attained
  rw [ground_exact _ (fun z => (he z).1) ⟨y,hy,(he y).2.mpr ⟨hp,hq⟩⟩ x,(he x).2]

end

end DFT.Lattice.KohnSham.Pinning
