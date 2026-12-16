/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Current.Example

/-!
# Two fluxes at equal hopping magnitude on all three bonds

## Main results

* `equal_hopping` realizes the same nonzero current with a common ground orbital.
* `distinct_flux` separates both the loop phases and the site potentials.
-/

namespace DFT.Lattice.Bridge.Current

noncomputable section
open Real Matrix
open scoped ComplexConjugate

namespace Triangle

def charge : Fin 3 → ℝ := ![1/7, 1/7, 5/7]

def orbital (i : Fin 3) : ℂ := ↑(√(charge i))

def equalModel (a : ℝ) : Mat := realize (kernel a 3 3 1) orbital

private lemma charge_pos (i) : 0 < charge i := by
  fin_cases i <;> norm_num [charge]

private lemma full (i) : orbital i ≠ 0 := by
  unfold orbital
  exact_mod_cast (Real.sqrt_pos.mpr (charge_pos i)).ne'

private lemma density (i) : ‖orbital i‖ ^ 2 = charge i := by
  rw [orbital, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq_sqrt (charge_pos i).le]

private lemma magnitude {a : ℝ} (ha : a = 1 ∨ a = -1) (i j : Fin 3) (hne : i ≠ j) :
    ‖equalModel a i j‖ ^ 2 = 98 := by
  rw [equalModel, realize, norm_div, div_pow, norm_mul, Complex.norm_conj, mul_pow,
    density, density, Complex.sq_norm, Complex.normSq_apply]
  rcases ha with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
    first | exact (hne rfl).elim | norm_num [kernel, link, charge]

theorem equal_hopping {a : ℝ} (ha : a = 1 ∨ a = -1) :
    let H := equalModel a
    (∑ i, ‖orbital i‖ ^ 2) = 1 ∧ (∀ i, ‖orbital i‖ ^ 2 = charge i) ∧
    Simple H orbital ∧ (∀ i j, i ≠ j → ‖H i j‖ ^ 2 = 98) ∧
    current H orbital 1 0 = 2 ∧ current H orbital 2 1 = 2 ∧ current H orbital 0 2 = 2 := by
  refine ⟨?_, density, ?_, magnitude ha, ?_⟩
  · norm_num [Fin.sum_univ_three, density, charge]
  · rw [equalModel, realization full, simple_kernel, determinant]
    rcases ha with rfl | rfl <;> norm_num
  · simp [current, equalModel, weighted_realize full, kernel, link]

private lemma diag_eq (a : ℝ) (i : Fin 3) :
    equalModel a i i * ↑(charge i) = kernel a 3 3 1 i i := by
  have he := congrFun (congrFun (weighted_realize full (kernel a 3 3 1)) i) i
  rw [← density, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp only [weighted] at he
  unfold equalModel
  linear_combination he

private lemma loop_eq (a : ℝ) :
    loop (equalModel a) * ((conj (orbital 0) * orbital 1) *
      (conj (orbital 1) * orbital 2) * (conj (orbital 2) * orbital 0)) =
    loop (kernel a 3 3 1) := by
  have he : weighted (equalModel a) orbital = kernel a 3 3 1 := weighted_realize full _
  rw [← he, loop, loop]
  unfold weighted
  ring

theorem distinct_flux :
    (¬ ∃ d : ℝ, ∀ i, equalModel 1 i i = equalModel (-1) i i + ↑d) ∧
    loop (equalModel 1) ≠ loop (equalModel (-1)) ∧
    ¬ Gauged (equalModel 1) (equalModel (-1)) := by
  have hl : loop (equalModel 1) ≠ loop (equalModel (-1)) := by
    intro he
    have hh := loop_eq 1
    rw [he, loop_eq] at hh
    have hr := congrArg Complex.re hh
    norm_num [loop, kernel, link, Complex.mul_re, Complex.mul_im] at hr
  refine ⟨?_, hl, fun h => hl (loop_invariant h).symm⟩
  rintro ⟨d,hd⟩
  have aux (i : Fin 3) :
      kernel 1 3 3 1 i i = kernel (-1) 3 3 1 i i + ↑d * ↑(charge i) := by
    rw [← diag_eq, ← diag_eq, hd, add_mul]
  have h₀ := congrArg Complex.re (aux 0)
  have h₂ := congrArg Complex.re (aux 2)
  norm_num [kernel, charge, Complex.mul_re] at h₀ h₂
  linarith

end Triangle

end

end DFT.Lattice.Bridge.Current
