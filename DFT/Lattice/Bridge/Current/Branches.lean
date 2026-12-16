/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Current.Criterion

/-!
# Counting the inverse branches

All but the weakest real bond must have positive sign.
Flipping that weakest sign can preserve strict positivity.
This gives an exact two-solution region.

## Main results

* `classify` lists all admissible reduced Hamiltonians.
* `two_iff` gives the exact ambiguity condition.
-/

namespace DFT.Lattice.Bridge.Current

noncomputable section
open Matrix
open scoped ComplexConjugate

namespace Triangle

variable {a b c j : ℝ}

variable {A B C : ℝ} {K : Mat}

def Branch (A B C j : ℝ) (K : Mat) : Prop :=
  Valid K ∧ |(K 0 1).re| = A ∧ |(K 1 2).re| = B ∧ |(K 2 0).re| = C ∧ -(K 0 1).im = j

lemma first_sign {x y : ℝ} (h : 0 < x + y) (hle : |x| ≤ |y|) : 0 < y := by
  by_contra! hy
  rw [abs_of_nonpos hy] at hle
  linarith [le_abs_self x]

lemma parameters : Branch A B C j (kernel a b c j) ↔
    Valid (kernel a b c j) ∧ |a| = A ∧ |b| = B ∧ |c| = C := by
  simp [Branch, kernel, link]

theorem classify (hab : A ≤ B) (hbc : B ≤ C) (h : Branch A B C j K) :
    K = kernel A B C j ∨ K = kernel (-A) B C j := by
  obtain ⟨hv, ha, hb, hc, hj⟩ := h
  have he := represented hv.1 hv.2.1
  rw [hj] at he
  have hh := pair_sums (show Valid
    (kernel (-(K 0 1).re) (-(K 1 2).re) (-(K 2 0).re) j) from
      Eq.mp (congrArg Valid he) hv)
  have h₁ := first_sign hh.2.1 (by rwa [abs_neg, abs_neg, ha, hb])
  have h₂ := first_sign hh.1 (by rw [abs_neg, abs_neg, ha, hc]; exact hab.trans hbc)
  have he₁ : -(K 1 2).re = B := by rw [← hb, abs_of_nonpos (by linarith)]
  have he₂ : -(K 2 0).re = C := by rw [← hc, abs_of_nonpos (by linarith)]
  rw [he₁, he₂] at he
  rcases le_total (K 0 1).re 0 with hn|hn
  · rw [abs_of_nonpos hn] at ha
    exact Or.inl (he.trans (by rw [ha]))
  rw [abs_of_nonneg hn] at ha
  exact Or.inr (he.trans (by rw [ha]))

lemma negative_iff (ha : 0 ≤ A) (hab : A ≤ B) (hbc : B ≤ C) :
    Valid (kernel (-A) B C j) ↔ j ^ 2 < B * C - A * (B + C) := by
  rw [simple_kernel, determinant]
  refine ⟨fun h => by linarith [h.2], fun h => ⟨?_, by linarith⟩⟩
  have hb := ha.trans hab
  by_contra! hn
  nlinarith [mul_nonneg ha (hb.trans hbc), mul_nonneg hb (show 0 ≤ A - C by linarith),
    sq_nonneg j]

theorem two_iff (ha : 0 ≤ A) (hab : A ≤ B) (hbc : B ≤ C) :
    (∃ K L : Mat, Branch A B C j K ∧ Branch A B C j L ∧ K ≠ L) ↔
      0 < A ∧ j ^ 2 < B * C - A * (B + C) := by
  constructor
  · rintro ⟨K,L,hk,hl,hn⟩
    have hu := classify hab hbc hk
    have hv := classify hab hbc hl
    have hh : Valid (kernel (-A) B C j) := by
      rcases hu with hu|hu
      · rcases hv with hv|hv
        · exact (hn (hu.trans hv.symm)).elim
        exact hv ▸ hl.1
      exact hu ▸ hk.1
    refine ⟨ha.lt_of_ne ?_, (negative_iff ha hab hbc).mp hh⟩
    rintro rfl
    simp only [neg_zero, or_self] at hu hv
    exact hn (hu.trans hv.symm)
  rintro ⟨hp, ht⟩
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have hv : Valid (kernel A B C j) := by
    rw [simple_kernel, determinant]
    exact ⟨by linarith, by nlinarith [mul_nonneg ha hb, mul_nonneg ha hc]⟩
  refine ⟨kernel A B C j, kernel (-A) B C j, parameters.mpr
    ⟨hv, abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg hc⟩, parameters.mpr
    ⟨(negative_iff ha hab hbc).mpr ht, by simp [abs_of_nonneg ha], abs_of_nonneg hb,
      abs_of_nonneg hc⟩, ?_⟩
  intro he
  have hh := congrArg (fun M => (M 0 1).re) he
  simp [kernel,link] at hh
  linarith

end Triangle

end

end DFT.Lattice.Bridge.Current
