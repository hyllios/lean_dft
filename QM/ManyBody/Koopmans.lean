/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.ManyBody.HartreeFockAufbau

/-!
# Koopmans' theorem for frozen Hartree–Fock orbitals

Changing the occupation of a single orbital has zero quadratic self-interaction.
For a Fock eigenorbital the change in total energy is its eigenvalue times the change in occupation.

## Main results

* `koopmans_removal` and `koopmans_addition` give the energy differences of the adjacent
  Slater projections obtained by removing an occupied orbital or filling an empty one.
-/

namespace QM.ManyBody

open Matrix

variable {M : ℕ} {h P : Matrix (Fin M) (Fin M) ℂ}
  {V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ} {u : Fin M → ℂ} {ε : ℝ}

/-- The direct and exchange self-interactions of a single orbital cancel. -/
lemma pairForm_rankOne_self (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (u : Fin M → ℂ) :
    pairForm V (rankOne u) (rankOne u) = 0 := by
  simp [pairForm, rankOne, vecMulVec_apply, mul_comm, mul_left_comm, mul_assoc]

/-- Frozen-orbital energy along an arbitrary change of occupation of a Fock eigenorbital. -/
theorem hfEnergy_add_smul_rankOne (hu : u ≠ 0) (he : fockMat h V P *ᵥ u = (ε : ℂ) • u)
    (t : ℝ) : hfEnergy h V (P + (t : ℂ) • rankOne u) = hfEnergy h V P + ε * t := by
  rw [hfEnergy_add_smul_fock, pairForm_rankOne_self, sum_mul_rankOne, he, dotProduct_smul,
    smul_eq_mul, mul_left_comm, inv_mul_cancel₀ (dotProduct_self_ne_zero hu)]
  simp

/-- Removing an occupied eigenorbital gives a Slater projection with one fewer particle
and frozen ionization energy `-ε`. -/
theorem koopmans_removal (hPh : Pᴴ = P) (hPP : P * P = P) (hu : u ≠ 0)
    (hocc : Pᵀ *ᵥ u = u) (he : fockMat h V P *ᵥ u = (ε : ℂ) • u) :
    let Q := P - rankOne u
    Qᴴ = Q ∧ Q * Q = Q ∧ Q.trace = P.trace - 1 ∧ hfEnergy h V Q - hfEnergy h V P = -ε := by
  rw [mulVec_transpose] at hocc
  obtain ⟨hQh, hQQ⟩ := proj_sub_rankOne hPh hPP hu hocc
  refine ⟨hQh, hQQ, by simp [trace_sub, trace_rankOne hu], ?_⟩
  have hd := hfEnergy_add_smul_rankOne hu he (-1)
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, ← sub_eq_add_neg,
    mul_neg, mul_one] at hd
  linarith

/-- Filling an empty eigenorbital gives a Slater projection with one more particle
and frozen energy cost `ε`. -/
theorem koopmans_addition (hPh : Pᴴ = P) (hPP : P * P = P) (hu : u ≠ 0)
    (hempty : Pᵀ *ᵥ u = 0) (he : fockMat h V P *ᵥ u = (ε : ℂ) • u) :
    let Q := P + rankOne u
    Qᴴ = Q ∧ Q * Q = Q ∧ Q.trace = P.trace + 1 ∧ hfEnergy h V Q - hfEnergy h V P = ε := by
  rw [mulVec_transpose] at hempty
  obtain ⟨hQh, hQQ⟩ := proj_add_rankOne hPh hPP hu hempty
  refine ⟨hQh, hQQ, by simp [trace_add, trace_rankOne hu], ?_⟩
  have hd := hfEnergy_add_smul_rankOne hu he 1
  simpa [sub_eq_iff_eq_add, add_comm] using hd

end QM.ManyBody
