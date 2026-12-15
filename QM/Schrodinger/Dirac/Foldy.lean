/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-! # Formal Foldy–Wouthuysen reduction of a static Dirac Hamiltonian

At t = 1/(4c), multiplying the Hamiltonian by 1/c² gives an integral
polynomial. We work modulo t⁵ over a possibly noncommutative ring.
The blocks P and V need not commute.
-/

namespace QM.Schrodinger.Dirac.Foldy

variable {R : Type*} [Ring R]

/-- Two by two block matrix. -/
abbrev Two (R : Type*) := Matrix (Fin 2) (Fin 2) R

/-- Coefficient n of the ordered product of two formal series. -/
def coeff (A B : ℕ → R) (n : ℕ) := ∑ k ∈ Finset.range (n + 1), A k * B (n - k)

/-- The double commutator with the odd block. -/
def double (P V : R) := P * (P * V - V * P) - (P * V - V * P) * P

variable (P V : R)

/-- Scaled Dirac Hamiltonian. -/
def H : ℕ → Two R
  | 0 => !![1, 0; 0, -1]
  | 1 => !![0, 4 * P; 4 * P, 0]
  | 2 => !![16 * V, 0; 0, 16 * V]
  | _ => 0

/-- Coefficients of the block diagonal Hamiltonian. -/
def D : ℕ → Two R
  | 0 => !![1, 0; 0, -1]
  | 2 => !![16 * V + 8 * P ^ 2, 0; 0, 16 * V - 8 * P ^ 2]
  | 4 => !![-(32 * P ^ 4) - 32 * double P V, 0; 0, 32 * P ^ 4 - 32 * double P V]
  | _ => 0

/-- Change from the two energy blocks to the original coordinates. -/
def U : ℕ → Two R
  | 0 => 1
  | 1 => !![0, -(2 * P); 2 * P, 0]
  | 2 => !![-(2 * P ^ 2), 0; 0, -(2 * P ^ 2)]
  | 3 => !![0, 12 * P ^ 3 + 16 * (V * P - P * V);
      -(12 * P ^ 3) + 16 * (V * P - P * V), 0]
  | 4 => !![22 * P ^ 4 + 16 * double P V, 0; 0, 22 * P ^ 4 - 16 * double P V]
  | _ => 0

/-- Negating the odd coefficients gives the inverse. -/
def W (n : ℕ) := if n % 2 = 0 then U P V n else -U P V n

-- Reduce convolution first, then expand the four entries.
local macro "block_product" : tactic =>
  `(tactic| (
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [coeff, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.reduceAdd,
        Nat.reduceSub, Nat.reduceMod, Nat.zero_mod, Nat.mod_self, Nat.mod_succ, tsub_zero,
        tsub_self, Nat.add_one_sub_one, zero_tsub, W, H, D, U, double, Fin.zero_eta, Fin.mk_one,
        Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply,
        Fin.reduceEq, neg_zero,
        Matrix.neg_apply, Matrix.add_apply, Matrix.zero_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val', zero_ne_one,
        one_ne_zero, OfNat.ofNat_ne_zero, zero_mul, mul_zero, add_zero, zero_add,
        mul_one, one_mul, ↓reduceIte] <;> noncomm_ring))

set_option maxHeartbeats 1500000 in -- heartbeats: expand five coefficients of both block products
/-- The transformation cancels all off-diagonal terms through order four. -/
theorem intertwines (n : ℕ) (hn : n ≤ 4) :
    coeff (H P V) (U P V) n = coeff (U P V) (D P V) n := by
  interval_cases n <;> block_product

set_option maxHeartbeats 1500000 in -- heartbeats: convolution and noncommutative normalization
/-- The inverse on the left through degree four. -/
theorem inverse_left (n : ℕ) (hn : n ≤ 4) :
    coeff (W P V) (U P V) n = if n = 0 then 1 else 0 := by
  interval_cases n <;> block_product

set_option maxHeartbeats 1500000 in -- heartbeats: convolution and noncommutative normalization
/-- The inverse on the right through degree four. -/
theorem inverse_right (n : ℕ) (hn : n ≤ 4) :
    coeff (U P V) (W P V) n = if n = 0 then 1 else 0 := by
  interval_cases n <;> block_product

end QM.Schrodinger.Dirac.Foldy
