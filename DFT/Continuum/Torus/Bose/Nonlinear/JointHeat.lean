/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.Nonlinear.Joint
import DFT.Continuum.Torus.Bose.Nonlinear.Heat

/-!
# Two perturbations of the same heat kernel

## Main results

* `joint_heat` compares two perturbations with one auxiliary attractive field.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose.Box

open ForMathlib QM.ManyBody.BoseMode Filter Topology Real

variable {D : ℕ} {β c g : ℝ}

open Matrix
open scoped Matrix.Norms.L2Operator

variable {d : ℝ} {S : Finset (Mom D)} {V U : Fn D} {m : Mom D → ℝ}

section Matrices

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A B : ℂ → Matrix ι ι ℂ} {M : Matrix ι ι ℂ}

private lemma joint_pow (hd : 0 ≤ d)
    (h : ∀ i j, Joint d (fun z ↦ A z i j) (fun z ↦ B z i j) (M i j)) (k : ℕ) (i j : ι) :
    Joint d (fun z ↦ (A z ^ k) i j) (fun z ↦ (B z ^ k) i j) ((M ^ k) i j) := by
  induction k generalizing i j with
  | zero =>
    by_cases hij : i = j
    · simpa [hij] using Joint.const (d := d) (show (0 : ℝ) ≤ 1 by norm_num)
    · simpa [Matrix.one_apply, hij] using Joint.const (d := d) (le_refl (0 : ℝ))
  | succ k ih =>
    simp only [pow_succ, Matrix.mul_apply]
    exact Joint.sum _ (fun l ↦ (ih i l).mul hd (h l j))

private lemma joint_exp (hd : 0 ≤ d)
    (h : ∀ i j, Joint d (fun z ↦ A z i j) (fun z ↦ B z i j) (M i j)) (i j : ι) :
    Joint d (fun z ↦ NormedSpace.exp (A z) i j) (fun z ↦ NormedSpace.exp (B z) i j)
      (NormedSpace.exp M i j) := by
  let term := fun (X : Matrix ι ι ℂ) (k : ℕ) ↦
    (((k.factorial : ℝ)⁻¹ : ℝ) : ℂ) * (X ^ k) i j
  refine Joint.lim (A := fun n ↦ ∑ k ∈ Finset.range n, term M k)
    (F := fun n z ↦ ∑ k ∈ Finset.range n, term (A z) k)
    (G := fun n z ↦ ∑ k ∈ Finset.range n, term (B z) k) ?_
    (fun t _ _ ↦ exp_entry_limit _ i j) (fun t _ _ ↦ exp_entry_limit _ i j)
    (exp_entry_limit M i j)
  intro n
  exact Joint.sum _ fun k ↦ (Joint.const (show (0 : ℝ) ≤ (k.factorial : ℝ)⁻¹ by positivity)).mul
    hd (joint_pow hd h k i j)

end Matrices

/-- Auxiliary field with nonpositive real Fourier coefficients. -/
def negative (m : Mom D → ℝ) : Fn D := fun q ↦ -(m q : ℂ)

theorem joint_heat (c g : ℝ) (hd : 0 ≤ d) (hm : ∀ q, PairBound d (V q) (U q) (m q))
    {t : ℝ} (ht : 0 ≤ t) (p r : S) :
    let K := fun W ↦ NormedSpace.exp (((-t : ℝ) : ℂ) • operator c g S W) p r
    Joint d (fun z ↦ K (along V z)) (fun z ↦ K (along U z)) (K (negative m)) := by
  intro K
  obtain ⟨x,hx⟩ := (Set.finite_range (fun i : S ↦ t * energy c g i.val)).bddAbove
  let A := fun W ↦ ((-t : ℝ) : ℂ) • operator c g S W + (x : ℂ) • (1 : Matrix S S ℂ)
  have he (W : Fn D) : K W = (Real.exp (-x) : ℂ) * NormedSpace.exp (A W) p r := by
    unfold K
    rw [shift_exp _ x]
    rfl
  simp_rw [he]
  refine (Joint.const (Real.exp_pos _).le).mul hd (joint_exp (A := fun z ↦ A (along V z))
    (B := fun z ↦ A (along U z)) (M := A (negative m)) hd ?_ p r)
  intro i j
  simp only [A, shift_entry]
  refine (Joint.const (ite_nonneg (sub_nonneg.mpr (hx (Set.mem_range_self i))) le_rfl)).add ?_
  have he' : Joint d (fun z ↦ -(↑t * (V (i.val - j.val) * z)))
      (fun z ↦ -(↑t * (U (i.val - j.val) * z))) (↑t * ↑(m (i.val - j.val))) := by
    have hh := hm (i.val-j.val)
    obtain ⟨s,e,h1,h2,h3,h4,h5,h6⟩ := hh
    have hb : PairBound d (-V (i.val-j.val)) (-U (i.val-j.val)) (m (i.val-j.val)) := by
      refine ⟨s,e,h1,h2,h3,by simpa,by simpa,?_⟩
      rw [neg_sub_neg, norm_sub_rev]
      exact h6
    simpa only [pow_one, neg_mul, mul_neg] using (Joint.const ht).mul hd (Joint.mono hb 1)
  simpa only [along, negative, Complex.ofReal_neg, mul_neg, neg_neg, neg_mul,
    mul_comm (V _), mul_comm (U _)] using he'

end DFT.Continuum.Torus.Bose.Box
