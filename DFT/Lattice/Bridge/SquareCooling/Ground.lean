/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.SquareCooling.Fit

/-!
# Closed interval of potentials for a common ground vector

The symmetric mode has energy three halves throughout.
The other dispersive pair decides when it remains lowest.

## Main results

* `ground_iff` finds both endpoints, including the degeneracies.
-/

namespace DFT.Lattice.Bridge.SquareCooling

noncomputable section
open Real Matrix Filter Topology
open DFT.Lattice.HK DFT.Lattice.KohnSham.Thermal Square
open Ensemble.SquareGOK (radius radius_pos radius_sq)

variable {u a β : ℝ}
open QM.Finite

def wave : Fin 6 → ℝ := ![0,2/5,1/5,4/5,2/5,0]

lemma wave_norm : wave ⬝ᵥ wave = 1 := by norm_num [dotProduct,wave,Fin.sum_univ_succ]

lemma wave_dens : dens occ4 wave = target := by
  funext i
  fin_cases i <;> norm_num [dens,occ4,wave,target,Fin.sum_univ_succ]

def mat (a : ℝ) := hamN H0sq occ4 (field (3/4) a)

lemma wave_eq (a : ℝ) : mat a *ᵥ wave = (3/2 : ℝ) • wave := by
  funext i
  fin_cases i <;> norm_num [mat,field,hamN,H0sq,occ4,mulVec,dotProduct,wave,
    Fin.sum_univ_succ]

lemma wave_energy (a : ℝ) : qf (mat a) wave = 3/2 := by
  rw [qf,wave_eq,dotProduct_smul,smul_eq_mul,wave_norm,mul_one]

lemma nonnegative (ha : |a| ≤ 3 / 4) :
    (mat a - (3/2 : ℝ) • 1).PosSemidef := by
  have hh : radius a ≤ 5 / 4 := by
    have := radius_pos a
    nlinarith [radius_sq a,sq_abs a,abs_nonneg a]
  have hn (i : Fin 6) : 0 ≤ levels (3/4) a i - 3/2 := by
    have := radius_pos a
    fin_cases i <;> norm_num [levels,central] <;> linarith
  let b := basis (3/4) a
  have he (i : Fin 6) : (mat a - (3/2 : ℝ) • 1) *ᵥ (b i).ofLp =
      (levels (3/4) a i - 3/2) • (b i).ofLp := by
    unfold mat b
    rw [sub_mulVec,smul_mulVec,one_mulVec,eigen,sub_smul]
  rw [Matrix.eq_sum_of_mulVec_eq b he]
  exact posSemidef_sum _ fun i _ =>
    (posSemidef_vecMulVec_self_star (b i).ofLp).smul (hn i)

theorem ground_iff : IsGroundState (mat a) wave ↔ |a| ≤ 3 / 4 := by
  constructor
  · intro h
    let w := modes (3/4) a 1
    have he := h.2 w
    have hw : w ⬝ᵥ w = mass (3/4) a 1 := by simp [w,gram]
    rw [wave_norm,mul_one,wave_energy,qf,mat,show w = modes (3/4) a 1 from rfl,
      equations,dotProduct_smul,smul_eq_mul] at he
    have hp : 0 < w ⬝ᵥ w := hw.symm ▸ mass_pos _ _ _
    have hl := le_of_mul_le_mul_right he hp
    change 3/2 ≤ 4 - 2 * radius a at hl
    have := radius_pos a
    nlinarith [radius_sq a,sq_abs a,abs_nonneg a]
  intro ha
  refine ⟨fun h => by have he := wave_norm; simp [h] at he,fun w => ?_⟩
  have hh := (nonnegative ha).dotProduct_mulVec_nonneg w
  rw [star_trivial,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
    smul_eq_mul] at hh
  rw [wave_energy,wave_norm,mul_one]
  exact sub_nonneg.mp hh

end

end DFT.Lattice.Bridge.SquareCooling
