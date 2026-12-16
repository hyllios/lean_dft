/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Finite.Gibbs

/-!
# State-dependent fluctuations of finite operators

## Main results

* `State.cs` controls real correlations in a mixed state.
* `State.fluctuation` computes the centered second moment.
-/

noncomputable section

namespace QM.ManyBody.Bose.Hubbard

open Matrix Filter Topology Real
open scoped ComplexOrder

variable {ι : Type} [Fintype ι]

abbrev Op (ι : Type) := Matrix ι ι ℂ

structure State (ι : Type) [Fintype ι] where
  R : Op ι
  pos : R.PosSemidef
  tr : R.trace = 1

namespace State

variable (s : State ι)

def mean (A : Op ι) := (QM.Finite.expect s.R A).re

lemma mean_trace (A : Op ι) : s.mean A = (s.R * A).trace.re := rfl

def pair (A B : Op ι) := s.mean (Aᴴ * B)

def size (A : Op ι) := √(s.pair A A)

@[simp] lemma mean_add (A B : Op ι) : s.mean (A + B) = s.mean A + s.mean B := by
  simp [mean_trace, Matrix.mul_add]

@[simp] lemma mean_sub (A B : Op ι) : s.mean (A - B) = s.mean A - s.mean B := by
  simp [mean_trace, Matrix.mul_sub]

@[simp] lemma mean_smul (x : ℝ) (A : Op ι) : s.mean (x • A) = x * s.mean A := by
  simp [mean_trace, trace_smul]

lemma mean_star (A : Op ι) : s.mean Aᴴ = s.mean A := by
  unfold mean QM.Finite.expect
  rw [trace_mul_comm, ← s.pos.isHermitian.eq, ← conjTranspose_mul, trace_conjTranspose,
    s.pos.isHermitian.eq]
  simp

lemma symm (A B : Op ι) : s.pair A B = s.pair B A := by
  rw [pair, pair, ← s.mean_star (Aᴴ * B), conjTranspose_mul, conjTranspose_conjTranspose]

lemma nonneg (A : Op ι) : 0 ≤ s.pair A A := by
  have he := (s.pos.mul_mul_conjTranspose_same A).trace_nonneg
  rw [trace_mul_comm, ← Matrix.mul_assoc, trace_mul_comm _ s.R] at he
  exact (Complex.nonneg_iff.mp he).1

lemma size_sq (A : Op ι) : s.size A ^ 2 = s.pair A A := sq_sqrt (s.nonneg A)

lemma size_nonneg (A : Op ι) : 0 ≤ s.size A := sqrt_nonneg _

lemma quadratic (A B : Op ι) (x : ℝ) :
    s.pair (A - x • B) (A - x • B) =
      s.pair A A - 2 * x * s.pair A B + x ^ 2 * s.pair B B := by
  simp only [pair, conjTranspose_sub, conjTranspose_smul, star_trivial, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, mean_sub, mean_smul]
  have h := s.symm A B
  unfold pair at h
  rw [h]
  ring

lemma cs (A B : Op ι) : |s.pair A B| ≤ s.size A * s.size B := by
  have hh (x : ℝ) := s.nonneg (A - x • B)
  simp_rw [s.quadratic] at hh
  have h : s.pair A B ^ 2 ≤ s.pair A A * s.pair B B := by
    rcases (s.nonneg B).eq_or_lt with hz | hp
    · by_cases he : s.pair A B = 0
      · simp [← hz, he]
      have h' := hh ((s.pair A A + 1) / (2 * s.pair A B))
      rw [← hz, mul_zero, add_zero, mul_comm 2, mul_assoc, div_mul_eq_mul_div,
        mul_comm 2] at h'
      field_simp at h'
      linarith
    · have h' := hh (s.pair A B / s.pair B B)
      field_simp at h'
      linarith
  apply le_of_sq_le_sq _ (mul_nonneg (s.size_nonneg _) (s.size_nonneg _))
  rwa [sq_abs, mul_pow, size_sq, size_sq]



lemma pair_sub (A B C : Op ι) (x : ℝ) :
    s.pair A (B - x • C) = s.pair A B - x * s.pair A C := by
  simp [pair, Matrix.mul_sub]

lemma size_add (A B : Op ι) : s.size (A + B) ≤ s.size A + s.size B := by
  apply le_of_sq_le_sq _ (add_nonneg (s.size_nonneg _) (s.size_nonneg _))
  have h := (le_abs_self _).trans (s.cs A B)
  rw [size_sq, add_sq, size_sq, size_sq]
  have hs := s.symm A B
  simp only [pair, conjTranspose_add, Matrix.add_mul, Matrix.mul_add, mean_add] at hs h ⊢
  linarith

lemma size_square {B : Op ι} {c : ℝ} (hb : B * Bᴴ * B = c • B)
    (hc : c ≤ 4) (X : Op ι) : s.size (B * X) ≤ 2 * s.size X := by
  have he : s.pair (Bᴴ * (B * X)) (Bᴴ * (B * X)) =
      c * s.pair (B * X) (B * X) := by
    have hh : B * (Bᴴ * (B * X)) = c • (B * X) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hb, Matrix.smul_mul]
    rw [pair, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, hh,
      Matrix.mul_smul, mean_smul, pair]
  have ht := (le_abs_self _).trans (s.cs X (Bᴴ * (B * X)))
  have ht' : s.pair X (Bᴴ * (B * X)) = s.pair (B * X) (B * X) := by
    rw [pair, pair, conjTranspose_mul, Matrix.mul_assoc]
  rw [ht'] at ht
  have hb' := pow_le_pow_left₀ (s.nonneg _) ht 2
  rw [mul_pow, size_sq, size_sq, he] at hb'
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (s.size_nonneg _))
  rw [size_sq, mul_pow, size_sq]
  rcases (s.nonneg (B * X)).eq_or_lt with hz | hp
  · rw [← hz]
    exact mul_nonneg (by norm_num) (s.nonneg _)
  · apply le_of_mul_le_mul_right _ hp
    nlinarith [mul_le_mul_of_nonneg_right hc
      (mul_nonneg (s.nonneg X) (s.nonneg (B * X)))]

variable [DecidableEq ι]

@[simp] lemma mean_one : s.mean 1 = 1 := by simp [mean_trace, s.tr]

@[simp] lemma size_one : s.size 1 = 1 := by simp [size, pair]

lemma fluctuation {A : Op ι} {z : ℝ} (hz : s.mean A = z) :
    s.size (A - z • 1) = √(s.pair A A - z ^ 2) := by
  rw [size, quadratic, pair, pair, pair, Matrix.mul_one, mean_star, hz, conjTranspose_one,
    Matrix.one_mul, mean_one]
  ring_nf

end State

end QM.ManyBody.Bose.Hubbard
