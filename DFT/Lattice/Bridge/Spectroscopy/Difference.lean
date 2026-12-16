/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Spectroscopy.Quench

/-!
# Opposite fields separated by a local quench

## Main results

* `before_six` gives equality of the first five derivatives and the initial value.
* `sixth_difference` proves that the coefficient at order six is nonlinear in the quench.
-/

namespace DFT.Lattice.Bridge.Square.Spectroscopy

open DFT.Lattice.HK QM.Finite QM.Finite.Spectroscopy Matrix
noncomputable section

variable (a g : ℝ)

/-- First two applications of the quenched Hamiltonian to the density excitation. -/
def X : Vec := ![-2/5, (4+2*g)/5, (2+g)/5, -2/5, -1/5, 2/5]

def Y : Vec := ![(-10-4*a-4*g)/5, (14+8*g+2*g^2)/5, (5+4*g+g^2)/5,
  (-2*g-5)/5, (-13-2*g)/10, (10-4*a+2*g)/5]

lemma site_seed : site 0 *ᵥ seed = seed := by
  funext i
  rw [start, site, mulVec_diagonal]
  fin_cases i <;> simp [occ4]

lemma qseed : quench a g *ᵥ seed = X g := by
  rw [quench, add_mulVec, first_step, smul_mulVec, site_seed, start]
  funext i
  fin_cases i <;> norm_num [once, X] <;> ring

lemma qx : quench a g *ᵥ X g = Y a g := by
  rw [quench, add_mulVec, rows, smul_mulVec]
  funext i
  fin_cases i <;> norm_num [site, occ4, mulVec_diagonal, X, Y] <;> ring

lemma one : orbital a g 1 = (g : ℂ) • seed := by
  rw [orbital, orbital, quench, add_mulVec, eigen, zero_add, smul_mulVec]
  rfl

lemma two : orbital a g 2 = (g : ℂ) • X g := by
  rw [orbital, one, mulVec_smul, qseed]

lemma three : orbital a g 3 = (g : ℂ) • Y a g := by
  rw [orbital, two, mulVec_smul, qx]

lemma four : orbital a g 4 = (g : ℂ) • (quench a g *ᵥ Y a g) := by
  rw [orbital, three, mulVec_smul]

lemma start_entry (j : ℕ) : entry a g 0 0 j = seed ⬝ᵥ orbital a g j := by
  rw [entry, Function.iterate_zero_apply, move _ site_symm, orbital]
  rfl

lemma first_entry (j : ℕ) : entry a g 0 1 j = (g : ℂ) * entry a g 0 0 j := by
  rw [start_entry, entry, Function.iterate_zero_apply, one, move _ site_symm,
    mulVec_smul, site_seed, smul_dotProduct, smul_eq_mul]

lemma reduce_four : entry a g 0 0 4 = (g : ℂ) * (X g ⬝ᵥ Y a g) := by
  rw [start_entry, four, dotProduct_smul, smul_eq_mul, move _ (quench_symm a g), qseed]

lemma reduce_five : entry a g 0 1 5 = (g : ℂ)^2 * (Y a g ⬝ᵥ Y a g) := by
  rw [first_entry, start_entry, orbital, four, mulVec_smul, dotProduct_smul, smul_eq_mul,
    move _ (quench_symm a g), qseed, move _ (quench_symm a g), qx]
  ring

lemma reduce_six : entry a g 0 0 6 = (g : ℂ) * (Y a g ⬝ᵥ quench a g *ᵥ Y a g) := by
  rw [start_entry, orbital, orbital, four, mulVec_smul, mulVec_smul, dotProduct_smul,
    smul_eq_mul, move _ (quench_symm a g), qseed, move _ (quench_symm a g), qx]

lemma earlier : entry a g 0 0 4 = entry (-a) g 0 0 4 ∧
    entry a g 0 1 3 = entry (-a) g 0 1 3 := by
  rw [reduce_four, reduce_four, first_entry, first_entry, start_entry, start_entry,
    three, three, dotProduct_smul, dotProduct_smul, start]
  simp [X, Y, dotProduct, Fin.sum_univ_succ]
  ring_nf
  simp

theorem before_six (n : ℕ) (hn : n < 6) :
    iteratedDeriv n (occupation a g) 0 = iteratedDeriv n (occupation (-a) g) 0 := by
  interval_cases n
  · rw [at_zero, at_zero, start_entry, start_entry, orbital, orbital]
  · exact (odd_zero a g 0).trans (odd_zero (-a) g 0).symm
  · rw [(even_orders a g).1, (even_orders (-a) g).1, first_entry, first_entry,
      start_entry, start_entry, start_entry, start_entry, one, one, two, two]
  · exact (odd_zero a g 1).trans (odd_zero (-a) g 1).symm
  · rw [(even_orders a g).2.1, (even_orders (-a) g).2.1, (earlier a g).1,
      (earlier a g).2]
    simp only [entry, two, Function.iterate_zero_apply]
  · exact (odd_zero a g 2).trans (odd_zero (-a) g 2).symm

lemma change06 : entry a g 0 0 6 - entry (-a) g 0 0 6 =
    (400 + 112 * (g : ℂ)) * a * g^2 / 25 := by
  rw [reduce_six, reduce_six]
  simp only [quench, add_mulVec, rows, smul_mulVec]
  simp [site, occ4, Y, dotProduct, Fin.sum_univ_succ, mulVec_diagonal]
  ring

lemma change15 : entry a g 0 1 5 - entry (-a) g 0 1 5 =
    32 * (a : ℂ) * g^3 / 25 := by
  rw [reduce_five, reduce_five]
  simp [Y, dotProduct, Fin.sum_univ_succ]
  ring

lemma qrows (x : Vec) : quench a g *ᵥ x =
    ![(5/2 + 2 * a + g) * x 0 - x 1 + x 4, -x 0 + (5/2 + g) * x 1 - x 2 - x 3 + x 5,
      -x 1 + (4 + g) * x 2 - x 4, -x 1 + x 3 - x 4,
      x 0 - x 2 - x 3 + 5/2 * x 4 - x 5, x 1 - x 4 + (5/2 - 2 * a) * x 5] := by
  rw [quench, add_mulVec, rows, smul_mulVec]
  funext i
  fin_cases i <;> simp [site, occ4, mulVec_diagonal] <;> ring

lemma change24 : entry a g 0 2 4 - entry (-a) g 0 2 4 =
    (120 + 48 * (g : ℂ)) * a * g^2 / 25 := by
  simp only [entry, Function.iterate_zero_apply, two, four]
  rw [move _ site_symm, move _ site_symm]
  rw [qrows, qrows]
  simp [site, occ4, X, Y, dotProduct, Fin.sum_univ_succ, mulVec_diagonal]
  ring

lemma change33 : entry a g 0 3 3 - entry (-a) g 0 3 3 =
    (160 + 64 * (g : ℂ)) * a * g^2 / 25 := by
  simp only [entry, Function.iterate_zero_apply, three]
  simp [site, occ4, Y, dotProduct, Fin.sum_univ_succ, mulVec_diagonal]
  ring

theorem sixth_difference :
    iteratedDeriv 6 (occupation a g) 0 - iteratedDeriv 6 (occupation (-a) g) 0 =
      -48 * (a : ℂ) * g^2 := by
  rw [(even_orders a g).2.2, (even_orders (-a) g).2.2]
  linear_combination -2 * change06 a g + 12 * change15 a g - 30 * change24 a g +
    20 * change33 a g

theorem distinguishes (ha : a ≠ 0) (hg : g ≠ 0) : occupation a g ≠ occupation (-a) g := by
  intro he
  have h := sixth_difference a g
  rw [he, sub_self] at h
  exact (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr ha))
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hg))) h.symm

end

end DFT.Lattice.Bridge.Square.Spectroscopy
