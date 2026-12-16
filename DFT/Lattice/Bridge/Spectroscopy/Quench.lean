/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Spectroscopy.Square

/-!
# Time derivatives after switching on a local potential

The square has a real symmetric generator. Moving it onto the two
arguments of a matrix element avoids exponentiating a symbolic matrix.

## Main results

* `odd_zero` shows time-reflection symmetry at every odd order.
* `even_orders` gives the second, fourth and sixth derivatives via orbitals.
-/

namespace DFT.Lattice.Bridge.Square.Spectroscopy

open DFT.Lattice.HK QM.Finite QM.Finite.Spectroscopy Matrix Complex
noncomputable section

def quench (a g : ℝ) : Op := shifted a + (g : ℂ) • site 0

def occupation (a g t : ℝ) := expect state (heisC (quench a g) t (site 0))

lemma site_symm : (site 0)ᵀ = site 0 := diagonal_transpose _

lemma quench_symm (a g : ℝ) : (quench a g)ᵀ = quench a g := by
  rw [quench, transpose_add, transpose_smul, symmetric, site_symm]

def orbital (a g : ℝ) : ℕ → Vec
  | 0 => ket
  | n + 1 => quench a g *ᵥ orbital a g n

/-- Symmetric bilinear pairing, since the Hamiltonian and initial state are real. -/
def entry (a g : ℝ) (n i j : ℕ) :=
  orbital a g i ⬝ᵥ (step (quench a g))^[n] (site 0) *ᵥ orbital a g j

variable (a g : ℝ)

lemma at_zero (n : ℕ) : iteratedDeriv n (occupation a g) 0 = entry a g n 0 0 := by
  unfold occupation
  rw [expectation_derivative, average]
  rfl

lemma entry_succ (n i j : ℕ) :
    entry a g (n + 1) i j = I * (entry a g n (i+1) j - entry a g n i (j+1)) := by
  unfold entry
  rw [Function.iterate_succ_apply', step, smul_mulVec, dotProduct_smul,
    sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec, move _ (quench_symm a g)]
  rfl

lemma entry_two (n i j : ℕ) : entry a g (n + 2) i j =
    2 * entry a g n (i+1) (j+1) - entry a g n (i+2) j - entry a g n i (j+2) := by
  rw [entry_succ, entry_succ, entry_succ, ← mul_sub, ← mul_assoc, I_mul_I]
  ring

lemma transpose_zero (i j : ℕ) : entry a g 0 i j = entry a g 0 j i := by
  unfold entry
  rw [Function.iterate_zero_apply, move _ site_symm, dotProduct_comm]

lemma transpose_order (n i j : ℕ) : entry a g n i j = (-1)^n * entry a g n j i := by
  induction n generalizing i j with
  | zero => rw [pow_zero, one_mul, transpose_zero]
  | succ n ih =>
    rw [entry_succ, entry_succ, ih (i+1) j, ih i (j+1), pow_succ]
    ring

theorem odd_zero (n : ℕ) : iteratedDeriv (2*n+1) (occupation a g) 0 = 0 := by
  rw [at_zero]
  have h := transpose_order a g (2*n+1) 0 0
  rw [pow_succ, pow_mul, neg_sq, one_pow, one_pow, one_mul, neg_one_mul] at h
  linear_combination h / 2

theorem even_orders :
    iteratedDeriv 2 (occupation a g) 0 = 2 * entry a g 0 1 1 - 2 * entry a g 0 0 2 ∧
    iteratedDeriv 4 (occupation a g) 0 = 2 * entry a g 0 0 4 - 8 * entry a g 0 1 3 +
      6 * entry a g 0 2 2 ∧
    iteratedDeriv 6 (occupation a g) 0 = -2 * entry a g 0 0 6 + 12 * entry a g 0 1 5 -
      30 * entry a g 0 2 4 + 20 * entry a g 0 3 3 := by
  simp only [at_zero, entry_two, Nat.reduceAdd]
  rw [transpose_zero a g 2 0, transpose_zero a g 4 0, transpose_zero a g 3 1,
    transpose_zero a g 6 0, transpose_zero a g 5 1, transpose_zero a g 4 2]
  exact ⟨by ring, by ring, by ring⟩

end

end DFT.Lattice.Bridge.Square.Spectroscopy
