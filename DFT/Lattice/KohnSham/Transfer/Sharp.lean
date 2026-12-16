/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.KohnSham.Transfer.Chemical

/-!
# Exact total number and correlated charge transfers

A transfer between two pairs of sectors with the same total
can be interpolated without ever changing the particle number.

## Main results

* `correlated` constructs a two-configuration interpolation.
* `sharp_of_separate` transfers a lower bound to the sharp problem.
-/

namespace DFT.Lattice.KohnSham.Transfer

noncomputable section
open Finset

variable {ι : Type*} [Fintype ι] {M N : ℕ} {a b μ ν e : ℝ}

def sharp (A : Data M) (B : Data N) (a b : ℝ) :=
  {e | ∃ p : Sector M × Sector N → ℝ, (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1 ∧
    ∑ k, p k * num k.1 = a ∧ ∑ k, p k * num k.2 = b ∧
    (∀ k, p k ≠ 0 → count k = a+b) ∧ ∑ k, p k * sumE A B k = e}

def exactTotal (A : Data M) (B : Data N) (ν : ℝ) :=
  {e | ∃ a b, a + b = ν ∧ e ∈ sharp A B a b}

variable {A : Data M} {B : Data N}

lemma forget (he : e ∈ sharp A B a b) : e ∈ separate A B a b := by
  obtain ⟨p,hp,hs,ha,hb,_,hc⟩ := he
  exact ⟨p,hp,hs,ha,hb,hc⟩

lemma weaken (he : e ∈ exactTotal A B ν) : e ∈ Costs count (sumE A B) ν := by
  obtain ⟨_,_,rfl,h⟩ := he
  exact relax (forget h)

lemma sharp_of_separate (he : e ∈ sharp A B a b) (hm : IsLeast (separate A B a b) e) :
    IsLeast (sharp A B a b) e := ⟨he,fun _ h => hm.2 (forget h)⟩

theorem correlated (A : Data M) (B : Data N)
    (i j : Sector M) (k l : Sector N) (h : num i + num k = num j + num l)
    {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) :
    (1-θ) * (A i + B k) + θ * (A j + B l) ∈
      sharp A B ((1-θ) * num i + θ * num j) ((1-θ) * num k + θ * num l) := by
  let p := fun s : Sector M × Sector N =>
    (if (i,k) = s then 1-θ else 0) + (if (j,l) = s then θ else 0)
  have he (f : Sector M × Sector N → ℝ) :
      ∑ s, p s * f s = (1-θ) * f (i,k) + θ * f (j,l) := by
    simp [p,add_mul,sum_add_distrib,ite_mul]
  obtain ⟨h0,h1⟩ := hθ
  refine ⟨p,fun s => add_nonneg (by split_ifs <;> linarith)
    (by split_ifs <;> linarith),by simpa using he (fun _ => 1),
    he (fun s => num s.1),he (fun s => num s.2),?_,he (sumE A B)⟩
  intro s hs
  have hh : s = (i,k) ∨ s = (j,l) := by
    by_contra! hh
    exact hs (by simp only [p,ite_eq_right (Ne.symm hh.1),ite_eq_right (Ne.symm hh.2),add_zero])
  rcases hh with rfl|rfl <;> simp only [count] <;> nlinarith [congrArg (θ * ·) h]

lemma pure (A : Data M) (B : Data N) (i : Sector M) (k : Sector N) :
    A i + B k ∈ sharp A B (num i) (num k) := by
  simpa using correlated A B i i k k rfl (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by simp)

end

end DFT.Lattice.KohnSham.Transfer
