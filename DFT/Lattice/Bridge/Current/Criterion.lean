/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Current.Triangle

/-!
# The strict ground-state criterion

Test the first diagonal entry and the remaining square
after eliminating that pivot. Strictness excludes all
degenerate ground eigenvalues.

## Main results

* `simple_kernel` characterizes all simple solutions on a triangle.
-/

namespace DFT.Lattice.Bridge.Current

noncomputable section
open Matrix
open scoped ComplexConjugate

namespace Triangle

variable {a b c j : ℝ}

lemma pair_sums (h : Valid (kernel a b c j)) :
    0 < a + c ∧ 0 < a + b ∧ 0 < b + c := by
  have hh (i l : Fin 3) (hn : i ≠ l) : 0 < (kernel a b c j i i).re := by
    have hu : ¬ ∃ z : ℂ, ∀ k, (Pi.single i (1 : ℂ) : Fin 3 → ℂ) k = z := by
      rintro ⟨z,hz⟩
      have he := (hz i).trans (hz l).symm
      simp [hn.symm] at he
    simpa [form, dotProduct, Pi.single_apply] using h.2.2 _ hu
  exact ⟨by simpa [kernel] using hh 0 1 (by decide),
    by simpa [kernel] using hh 1 2 (by decide),
    by simpa [kernel] using hh 2 0 (by decide)⟩

lemma determinant_pos (h : Valid (kernel a b c j)) : 0 < determinant a b c j := by
  have hp := (pair_sums h).1
  let v : Fin 3 → ℂ := ![-link a j, ↑(a + c), 0]
  have hv : ¬ ∃ z : ℂ, ∀ i, v i = z := by
    rintro ⟨z, hz⟩
    have he : (↑(a + c) : ℂ) = 0 := (hz 1).trans (hz 2).symm
    exact hp.ne' (by exact_mod_cast he)
  have he := (mul_pos hp (h.2.2 v hv)).trans_eq (square a b c j v)
  have hz : pivot a c j (v 0 - v 2) (v 1 - v 2) = 0 := by
    simp [pivot, v]
    ring
  rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at he
  exact pos_of_mul_pos_left he (sq_nonneg _)

theorem simple_kernel :
    Valid (kernel a b c j) ↔ 0 < a + c ∧ 0 < determinant a b c j := by
  refine ⟨fun h => ⟨(pair_sums h).1, determinant_pos h⟩, ?_⟩
  rintro ⟨hp,hd⟩
  refine ⟨hermitian _ _ _ _, zero_row _ _ _ _, fun v hv => ?_⟩
  apply pos_of_mul_pos_right _ hp.le
  rw [square]
  by_cases h : v 1 = v 2
  · have hn : v 0 ≠ v 2 := by
      intro he
      apply hv
      exact ⟨v 2, fun i => by fin_cases i <;> first | exact he | exact h | rfl⟩
    have hh : (↑(a + c) : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have hz : pivot a c j (v 0 - v 2) (v 1 - v 2) ≠ 0 := by
      rw [pivot, h, sub_self, mul_zero, add_zero]
      exact mul_ne_zero hh (sub_ne_zero.mpr hn)
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hz))
      (mul_nonneg hd.le (sq_nonneg _))
  exact add_pos_of_nonneg_of_pos (sq_nonneg _)
    (mul_pos hd (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h))))

end Triangle

end

end DFT.Lattice.Bridge.Current
