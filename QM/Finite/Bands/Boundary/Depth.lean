/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Bands.Nearsightedness

/-!
# Comparing short walks with different boundary conditions

A walk that sees a changed bond must reach the boundary and
spend one step there before returning to the bulk.

## Main results

* `Match.mul` adds degrees while preserving the comparison.
* `Match.pow` propagates equality through matrix powers.
-/

namespace QM.Finite.Bands.Boundary

noncomputable section
open Matrix Real QM.Finite
open scoped InnerProductSpace

variable {ι : Type*} {d : ι → ℕ} {H K : Matrix ι ι ℂ}

structure Match (d : ι → ℕ) (n : ℕ) (H K : Matrix ι ι ℂ) : Prop where
  range : ∀ i j, d i + n < d j ∨ d j + n < d i → H i j = 0 ∧ K i j = 0
  same : ∀ i j, n ≤ d i + d j → H i j = K i j

namespace Match

variable {m n : ℕ} {A B : Matrix ι ι ℂ}

lemma one [DecidableEq ι] (d : ι → ℕ) (n : ℕ) :
    Match d n (1 : Matrix ι ι ℂ) 1 := by
  refine ⟨?_,fun _ _ _ => rfl⟩
  intro i j h
  have he : i ≠ j := by rintro rfl; omega
  simp [he]

lemma sub (h : Match d n H K) (h' : Match d n A B) : Match d n (H-A) (K-B) := by
  constructor
  · intro i j he
    obtain ⟨e,f⟩ := h.range i j he
    obtain ⟨u,v⟩ := h'.range i j he
    simp [e,f,u,v]
  · intro i j he
    simp [h.same i j he,h'.same i j he]

lemma scale (h : Match d n H K) (c : ℂ) : Match d n (c • H) (c • K) := by
  constructor
  · intro i j he
    obtain ⟨e,f⟩ := h.range i j he
    simp [e,f]
  · intro i j he
    simp [h.same i j he]

variable [Fintype ι]

theorem mul (h : Match d n H K) (h' : Match d m A B) : Match d (n+m) (H*A) (K*B) := by
  constructor
  · intro i j he
    have hz (k : ι) : H i k * A k j = 0 ∧ K i k * B k j = 0 := by
      by_cases hl : d i + n < d k ∨ d k + n < d i
      · obtain ⟨e,f⟩ := h.range i k hl
        simp [e,f]
      obtain ⟨e,f⟩ := h'.range k j (by omega)
      simp [e,f]
    exact ⟨Finset.sum_eq_zero fun k _ => (hz k).1,Finset.sum_eq_zero fun k _ => (hz k).2⟩
  · intro i j he
    rw [Matrix.mul_apply,Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hl : n ≤ d i + d k
    · by_cases hr : m ≤ d k + d j
      · rw [h.same i k hl,h'.same k j hr]
      obtain ⟨e,f⟩ := h.range i k (by omega)
      simp [e,f]
    obtain ⟨e,f⟩ := h'.range k j (by omega)
    simp [e,f]

theorem pow [DecidableEq ι] (h : Match d 1 H K) (n : ℕ) :
    Match d n (H^n) (K^n) := by
  induction n with
  | zero => simpa only [pow_zero] using one d 0
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

end Match

end

end QM.Finite.Bands.Boundary
