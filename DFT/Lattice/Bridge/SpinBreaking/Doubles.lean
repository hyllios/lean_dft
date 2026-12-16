/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.SpinBreaking.Orbitals
import QM.ManyBody.Wavefunction.SizeConsistency
import Mathlib.RingTheory.Nilpotent.Exp

/-!
# Configuration interaction and coupled cluster on one fragment

The bonding and antibonding pairs span an invariant subspace of
the four-state dimer matrix. In this block a double substitution
is square zero and its exponential is exactly linear.

## Main results

* `block_action` identifies the molecular-orbital Hamiltonian.
* `ccd` evaluates the transformed reference column at the physical root.
* `ci_ground` identifies the normalized ground vector with the CI line.
-/

namespace DFT.Lattice.Bridge.SpinBreaking

noncomputable section
open Real Matrix HubbardDimer
open scoped ComplexConjugate
open DFT.Lattice.TDDFT QM.ManyBody

def basis : Matrix (Fin 4) (Fin 2) ℝ :=
  !![1/2,1/2; 1/2,-1/2; 1/2,-1/2; 1/2,1/2]

def block (t U : ℝ) := ciOne (U/2-2*t) (U/2+2*t) (U/2)

theorem block_action (t U : ℝ) : hubD t U * basis = basis * block t U := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [hubD,basis,block,ciOne,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

lemma basis_orthogonal : basisᵀ * basis = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [basis,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]

def cluster (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0,0;r,0]

lemma cluster_exp (r : ℝ) : IsNilpotent.exp (cluster r) = 1 + cluster r := by
  have he : cluster r ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pow_two,cluster,Matrix.mul_apply,Fin.sum_univ_two]
  rw [IsNilpotent.exp_eq_sum he,Finset.sum_range_succ,Finset.sum_range_succ]
  simp

lemma exponential_ci (r : ℝ) :
    IsNilpotent.exp (cluster r) *ᵥ ![1,0] = ![1,r] := by
  rw [cluster_exp]
  ext i
  fin_cases i <;> norm_num [cluster,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.one_apply]

def amplitude (t U : ℝ) := -U/(cH t U + 4*t)

def residual (t U r : ℝ) := U/2 + 4*t*r - U/2*r^2

theorem similarity (t U r : ℝ) :
    (IsNilpotent.exp (cluster (-r)) * block t U * IsNilpotent.exp (cluster r)) *ᵥ ![1,0] =
      ![U/2-2*t+U/2*r,residual t U r] := by
  rw [cluster_exp,cluster_exp]
  ext i
  fin_cases i <;>
    norm_num [cluster,block,ciOne,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
      Matrix.mul_apply,Matrix.one_apply,residual]
  ring

variable {t U : ℝ}

lemma root_pos (ht : 0 < t) (U : ℝ) : 0 < cH t U + 4*t := by
  linarith [cH_nonneg (t := t) (U := U)]

theorem ccd (ht : 0 < t) (U : ℝ) :
    let r := amplitude t U
    (IsNilpotent.exp (cluster (-r)) * block t U * IsNilpotent.exp (cluster r)) *ᵥ ![1,0] =
      ![E0 t U,0] := by
  dsimp only
  rw [similarity]
  have hp' : cH t U + t*4 ≠ 0 := by linarith [root_pos ht U]
  have hp := root_pos ht U
  have he := cH_sq (t := t) (U := U)
  ext i
  fin_cases i <;> simp [E0,residual,amplitude] <;> field_simp
  · linarith
  · linear_combination U * he

def scale (t U : ℝ) := (cH t U-U+4*t)/(2*nH t U)

theorem ci_ground (ht : 0 < t) (U : ℝ) :
    0 < scale t U ∧
    hubDGround t U = scale t U • (basis *ᵥ ![1,amplitude t U]) := by
  have hp := root_pos ht U
  have hp' : cH t U + t*4 ≠ 0 := by linarith [root_pos ht U]
  have hn := nH_pos (U := U) ht.ne'
  constructor
  · exact div_pos (add_pos (cH_sub_pos ht.ne') (by positivity)) (by positivity)
  ext i
  fin_cases i <;>
    norm_num [hubDGround,basis,scale,amplitude,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;>
    field_simp <;> linarith [cH_sq (t := t) (U := U)]

end

end DFT.Lattice.Bridge.SpinBreaking
