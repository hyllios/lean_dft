/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Spectroscopy.Square
import DFT.Lattice.Bridge.Square

/-!
# Resolving the hidden field with an additional hopping probe

## Main results

* `bond_lift` identifies the signed matrix with the fermionic lift.
* `bond_first` and `bond_slope` recover the signed field in linear response.
-/

namespace DFT.Lattice.Bridge.Square.Spectroscopy

open DFT.Lattice.Fermions DFT.Lattice.TDDFT QM.Finite QM.Finite.Spectroscopy Matrix

noncomputable section

/-- Probe a diagonal of the four-site square. -/
def link : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 1, 0; 0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0]

def bond : Op :=
  !![0, 0, 0, -1, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1;
    -1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0]

theorem bond_lift (i j : Fin 6) : bond i j = (Γ link (cfg i) (cfg j) : ℂ) := by
  simp only [Γ, amp, QM.ManyBody.slater, τs_cfg]
  fin_cases i <;> fin_cases j <;>
    simp +decide [Fin.sum_univ_succ, Matrix.det_fin_two, Function.update, link, pos, bond,
      Finset.filter_singleton]

lemma bond_symmetric : bondᵀ = bond := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bond]

lemma bond_seed : bond *ᵥ ket = ![-4/5, 0, 0, 0, 0, 1/5] := by
  funext i
  fin_cases i <;> norm_num [mulVec, dotProduct, bond, ket, ψsq, Fin.sum_univ_succ]

theorem bond_first (a : ℝ) :
    moment (shifted a) state bond 1 = 17/10 + 6 * (a : ℂ)/5 := by
  rw [moment, average, pow_one, ← mulVec_mulVec, ← mulVec_mulVec, move _ bond_symmetric,
    bond_seed, rows]
  simp [dotProduct, Fin.sum_univ_succ]
  ring

theorem bond_slope (a : ℝ) :
    iteratedDeriv 1 (signal (shifted a) state bond bond) 0 = -2 * (17/10 + 6 * (a : ℂ)/5) := by
  simpa only [Nat.mul_zero, Nat.zero_add, pow_zero, mul_one, bond_first] using
    odd_derivative (stationary a).1 (stationary a).2 bond 0

end

end DFT.Lattice.Bridge.Square.Spectroscopy
