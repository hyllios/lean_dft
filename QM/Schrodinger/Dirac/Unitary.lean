/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Schrodinger.Dirac.Foldy
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! # Formal unitarity for self-adjoint odd block and electrostatic potential -/

namespace QM.Schrodinger.Dirac.Foldy

variable {R : Type*} [Ring R]

set_option maxHeartbeats 1200000 in -- heartbeats: adjoints of five two-by-two coefficients
theorem adjoint [StarRing R] {P V : R} (hp : star P = P) (hv : star V = V)
    (n : ℕ) : star (U P V n) = W P V n := by
  by_cases hn : n ≤ 4
  · interval_cases n <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp only [W, U, double, Matrix.star_apply, Matrix.neg_apply, Fin.zero_eta, Fin.mk_one,
        Fin.isValue, Matrix.of_apply, Matrix.one_apply, Fin.reduceEq, neg_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.cons_val', Nat.reduceMod, Nat.mod_self, Nat.mod_succ,
        Nat.zero_mod, one_ne_zero, zero_ne_one, ↓reduceIte, star_one, star_zero, star_ofNat,
        star_mul, star_pow, star_neg, star_add, star_sub, hp, hv] <;> noncomm_ring
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ n from Nat.lt_of_not_ge hn)
  have he : U P V (5 + k) = 0 := by rw [add_comm]; rfl
  simp [W, he]

/-- Products of the adjoint with the transformation are the identity through degree four. -/
theorem unitary [StarRing R] {P V : R} (hp : star P = P) (hv : star V = V)
    (n : ℕ) (hn : n ≤ 4) :
    coeff (fun k ↦ star (U P V k)) (U P V) n = (if n = 0 then 1 else 0) ∧
    coeff (U P V) (fun k ↦ star (U P V k)) n = (if n = 0 then 1 else 0) := by
  simp_rw [adjoint hp hv]
  exact ⟨inverse_left P V n hn, inverse_right P V n hn⟩

end QM.Schrodinger.Dirac.Foldy
