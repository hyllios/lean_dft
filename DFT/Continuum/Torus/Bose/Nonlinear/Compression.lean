/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.Nonlinear.Comparison

/-!
# Comparing two compressions of a matrix exponential

## Main results

* `major_exp_sub` bounds the difference by the terms lost on compression.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose.Box

open ForMathlib QM.ManyBody.BoseMode Filter Topology Real

variable {D : ℕ} {β c g : ℝ}

open Matrix
open scoped Matrix.Norms.L2Operator

lemma Major.at_one {f : ℂ → ℂ} {a : ℂ} (h : Major f a) : ‖f 1‖ ≤ a.re := by
  induction h with
  | mono x n => simp
  | add _ _ u v => exact (norm_add_le _ _).trans (add_le_add u v)
  | lim _ hv ha ih =>
    have hv' := hv 1 zero_le_one le_rfl
    simp only [Complex.ofReal_one] at hv'
    exact le_of_tendsto_of_tendsto hv'.norm (Complex.continuous_re.continuousAt.tendsto.comp ha)
      (Eventually.of_forall ih)

variable {I J : Type} [Fintype I] [Fintype J]

private lemma partition_sum (e : I ↪ J) [DecidableEq J] (f : J → ℂ) (g : I → ℂ) :
    (∑ j, f j) - ∑ i, g i =
      (∑ j ∈ (Finset.univ \ Finset.univ.map e), f j) + ∑ i, (f (e i) - g i) := by
  rw [Finset.sum_sub_distrib, ← add_sub_assoc, ← Finset.sum_map,
    Finset.sum_sdiff (Finset.subset_univ _)]

lemma major_sum_sub (e : I ↪ J) {f : J → ℂ → ℂ} {g : I → ℂ → ℂ} {a : J → ℂ} {b : I → ℂ}
    (h : ∀ j, Major (f j) (a j)) (k : ∀ i, Major (fun z ↦ f (e i) z - g i z) (a (e i) - b i)) :
    Major (fun z ↦ (∑ j, f j z) - ∑ i, g i z) ((∑ j, a j) - ∑ i, b i) := by
  classical
  simp_rw [partition_sum e]
  exact (Major.sum _ h).add (Major.sum _ k)

variable [DecidableEq I] [DecidableEq J]
  {A : ℂ → Matrix J J ℂ} {B : Matrix J J ℂ}
  {C : ℂ → Matrix I I ℂ} {E : Matrix I I ℂ}

private lemma major_pow_sub (e : I ↪ J) (h : ∀ i j, Major (fun z ↦ A z i j) (B i j))
    (ha : ∀ z i j, A z (e i) (e j) = C z i j) (hb : ∀ i j, B (e i) (e j) = E i j)
    (n : ℕ) (i j : I) :
    Major (fun z ↦ (A z ^ n) (e i) (e j) - (C z ^ n) i j)
      ((B ^ n) (e i) (e j) - (E ^ n) i j) := by
  induction n generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq, sub_self]
    exact Major.zero
  | succ n ih =>
    simp only [pow_succ, Matrix.mul_apply]
    refine major_sum_sub e (fun k ↦ (major_pow h n (e i) k).mul (h k (e j))) ?_
    intro k
    simp only [← ha, ← hb, ← sub_mul]
    exact (ih i k).mul (h (e k) (e j))

lemma major_exp_sub (e : I ↪ J) (h : ∀ i j, Major (fun z ↦ A z i j) (B i j))
    (ha : ∀ z i j, A z (e i) (e j) = C z i j) (hb : ∀ i j, B (e i) (e j) = E i j)
    (i j : I) :
    Major (fun z ↦ NormedSpace.exp (A z) (e i) (e j) - NormedSpace.exp (C z) i j)
      (NormedSpace.exp B (e i) (e j) - NormedSpace.exp E i j) := by
  refine Major.lim (F := fun n z ↦
    (∑ k ∈ Finset.range n, (((k.factorial : ℝ)⁻¹ : ℝ) : ℂ) * (A z ^ k) (e i) (e j)) -
    ∑ k ∈ Finset.range n, (((k.factorial : ℝ)⁻¹ : ℝ) : ℂ) * (C z ^ k) i j) ?_
    (fun t _ _ ↦ (exp_entry_limit (A t) (e i) (e j)).sub (exp_entry_limit (C t) i j))
    ((exp_entry_limit B (e i) (e j)).sub (exp_entry_limit E i j))
  intro n
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  exact Major.sum _ fun k ↦ (Major.const (show (0 : ℝ) ≤ (k.factorial : ℝ)⁻¹ by positivity)).mul
    (major_pow_sub e h ha hb k i j)

end DFT.Continuum.Torus.Bose.Box
