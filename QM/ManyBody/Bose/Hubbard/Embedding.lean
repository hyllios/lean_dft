/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.ManyBody.Bose.Hubbard.Local
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Splitting off one site in the Bose--Hubbard model

## Main results

* `lift_test` transports the transition identities to an arbitrary bath.
* `vacancy` bounds the probability of finding the distinguished site empty.
-/

noncomputable section

namespace QM.ManyBody.Bose.Hubbard

open Matrix Filter Topology Real
open scoped ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open scoped Kronecker

variable {k : ℕ}

def embed (ι : Type) [DecidableEq ι] (A : Op (Level k)) : Op (Level k × ι) :=
  A ⊗ₖ (1 : Op ι)

def bath (k : ℕ) (X : Op ι) : Op (Level k × ι) := (1 : Op (Level k)) ⊗ₖ X

lemma embed_mul (X Y : Op (Level k)) : embed ι X * embed ι Y = embed ι (X * Y) := by
  rw [embed, embed, ← mul_kronecker_mul, Matrix.mul_one]
  rfl

omit [Fintype ι] in
lemma embed_sub (X Y : Op (Level k)) : embed ι (X - Y) = embed ι X - embed ι Y := by
  ext i j
  simp [embed, kroneckerMap_apply, sub_mul]

omit [Fintype ι] in
lemma embed_star (X : Op (Level k)) : (embed ι X)ᴴ = embed ι Xᴴ := by
  rw [embed, conjTranspose_kronecker, conjTranspose_one]
  rfl

omit [Fintype ι] [DecidableEq ι] in
lemma bath_star (k : ℕ) (X : Op ι) : (bath k X)ᴴ = bath k Xᴴ := by
  rw [bath, conjTranspose_kronecker, conjTranspose_one]
  rfl

lemma separate (B : Op (Level k)) (X : Op ι) :
    embed ι B * bath k X = bath k X * embed ι B := by
  simp only [embed, bath, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

lemma embed_transition {B : Op (Level k)} (hb : Transition B) :
    Transition (embed ι B) := by
  obtain ⟨c, he, hc⟩ := hb
  refine ⟨c, ?_, hc⟩
  rw [embed_star, embed_mul, embed_mul, he, embed, smul_kronecker]
  rfl

lemma lift_test {B C : Op (Level k)} {ε r : ℝ} (W F : Op ι) (V : Op (Level k))
    (hb : Transition B) (hc : Transition C) (hl : ladder k * B = 0)
    (hr : B * (ladder k)ᴴ = r • C) (hd : B * V - V * B = ε • B) (hs : C * ladder k = B) :
    Test (embed ι V + bath k W) (embed ι (ladder k)) (bath k F)
      (embed ι B) (embed ι C) ε r := by
  refine ⟨embed_transition hb, embed_transition hc, ?_, ?_, ?_, separate _ _, ?_, ?_⟩
  · rw [embed_mul, hl, embed, zero_kronecker]
  · rw [embed_star, embed_mul, hr, embed, smul_kronecker]
    rfl
  · rw [Matrix.mul_add, Matrix.add_mul, separate, add_sub_add_right_eq_sub,
      embed_mul, embed_mul, ← embed_sub, hd, embed, smul_kronecker]
    rfl
  · rw [bath_star, separate]
  · rw [embed_mul, hs]

lemma vacancy (s : State (Level k × ι)) :
    1 - s.pair (embed ι (ladder k)) (embed ι (ladder k)) ≤ s.mean (embed ι (empty k)) := by
  rw [State.pair, embed_star, embed_mul, number, ← s.mean_one, sub_le_iff_le_add]
  simp only [State.mean_trace, trace, diag_apply, Matrix.mul_one, Complex.re_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hd : empty k = diagonal (fun j : Level k ↦ if j = 0 then (1 : ℂ) else 0) := by
    ext x y
    simp [empty, row, single_apply, diagonal_apply]
    split_ifs <;> simp_all
    grind
  rw [hd]
  have h : (1 : Op ι) = diagonal fun _ ↦ (1 : ℂ) := by simp
  simp only [embed, h, diagonal_kronecker_diagonal, mul_diagonal, mul_one]
  by_cases hi : i.1 = 0
  · simp [hi]
  · have hh : 1 ≤ (i.1.val : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_of_ne hi)
    have hp := (Complex.nonneg_iff.mp (s.pos.diag_nonneg (i := i))).1
    simpa [hi] using le_mul_of_one_le_right hp hh

end QM.ManyBody.Bose.Hubbard
