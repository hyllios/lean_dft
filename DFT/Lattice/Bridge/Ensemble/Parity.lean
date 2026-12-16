/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Ensemble.Symmetric

/-!
# The invisible upper singlet

The parity basis gives the complete matrix of the imbalance probe.
Only transitions involving the odd level survive.

## Main results

* `Dimer.probe_table` computes all transition amplitudes.
* `Dimer.neutral_density` fixes the density for all ordered ensembles.
* `Dimer.upper_continuous` and `Dimer.antibonding_pair` track the double
  excitation from zero interaction.
-/

namespace DFT.Lattice.Bridge.Ensemble
namespace Dimer

noncomputable section
open Real Matrix QM.Finite QM.Finite.Ensemble HubbardDimer HubbardDimer.Response

variable {t U : ℝ}

def flip (u : Fin 3 → ℂ) : Fin 3 → ℂ := ![u 2,u 1,u 0]

theorem parity (t U : ℝ) :
    flip (symVec t U 0).ofLp = (symVec t U 0).ofLp ∧
    flip (symVec t U 1).ofLp = -(symVec t U 1).ofLp ∧
    flip (symVec t U 2).ofLp = (symVec t U 2).ofLp := by
  refine ⟨?_,?_,?_⟩ <;> ext i <;> fin_cases i <;> simp [flip, symVec, parityRows]

def line (t U : ℝ) (i j : Fin 3) : ℂ :=
  star (symVec t U i).ofLp ⬝ᵥ bias *ᵥ (symVec t U j).ofLp

theorem probe_table (t U : ℝ) (i j : Fin 3) :
    line t U i j = !![(0 : ℂ),ionicAmp t U,0; ionicAmp t U,0,covAmp t U;
      0,covAmp t U,0] i j := by
  have he : (halfRoot : ℂ)^2 = 1/2 := by
    rw [← Complex.ofReal_pow, halfRoot_sq]
    norm_num
  fin_cases i <;> fin_cases j <;>
    norm_num [line, symVec, parityRows, bias, dotProduct, mulVec, Fin.sum_univ_three] <;>
      ring_nf <;> rw [he] <;> ring

theorem dark (t U : ℝ) : line t U 0 2 = 0 := by rw [probe_table]; rfl

theorem neutral_density (ht : 0 < t) (U : ℝ) (w : Weights 3) :
    energy bias w (symBasis ht U) = 0 := by
  have hz (i : Fin 3) : (proj (symBasis ht U i) * bias).trace = 0 := by
    rw [symBasis_eq, proj, trace_mul_comm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
    change line t U i i = _
    rw [probe_table]
    fin_cases i <;> rfl
  simp [energy, state, Matrix.sum_mul, trace_sum, trace_smul, hz]

theorem neutral_optimal (ht : 0 < t) (U : ℝ) {p q : ℝ} (h : Allowed p q) :
    energy (symH t U) (weights h) (symBasis ht U) = neutral t U p q := by
  have he (i : Fin 3) :
      (proj (symBasis ht U i) * symH t U).trace = (symE t U i : ℂ) := by
    rw [proj, trace_mul_comm, mul_vecMulVec, trace_vecMulVec, sym_eigen, smul_dotProduct,
      ← EuclideanSpace.inner_eq_star_dotProduct, orthonormal_iff_ite.mp (symBasis ht U).orthonormal]
    simp
  rw [energy, state, Matrix.sum_mul, trace_sum, Complex.re_sum]
  simp only [smul_mul_assoc, trace_smul, smul_eq_mul, he, ← Complex.ofReal_mul, Complex.ofReal_re]
  simp [Fin.sum_univ_three, symE, weights, neutral, E0]
  ring

theorem upper_continuous (ht : 0 < t) (j : Fin 3) :
    Continuous (fun u : ℝ => symVec t u 2 j) := by
  have ha : Continuous (ionicAmp t) := by
    unfold ionicAmp
    apply Continuous.div _ _ (fun u => (length_pos ht u).ne')
    · unfold cH; fun_prop
    · unfold length cH; fun_prop
  have hb : Continuous (covAmp t) := by
    unfold covAmp
    apply Continuous.div continuous_const _ (fun u => (length_pos ht u).ne')
    unfold length cH
    fun_prop
  fin_cases j <;> simp only [symVec, WithLp.ofLp_toLp, parityRows, of_apply,
    cons_val_two, vecHead, vecTail, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk] <;> fun_prop

theorem free_split (ht : 0 < t) : cH t 0 = 4*t := by
  have h := cH_nonneg (t := t) (U := 0)
  nlinarith [cH_sq (t := t) (U := 0)]

theorem antibonding_pair (ht : 0 < t) :
    (symVec t 0 2).ofLp = ![(1/2 : ℂ), -(halfRoot : ℂ), 1/2] := by
  have hp := length_pos ht 0
  have he : ionicAmp t 0 = halfRoot := by
    have hu := amp_unit ht 0
    have hs : covAmp t 0 = ionicAmp t 0 := by rw [covAmp, ionicAmp, free_split ht, sub_zero]
    rw [hs] at hu
    have h : 0 < ionicAmp t 0 := by rw [ionicAmp, free_split ht, sub_zero]; positivity
    have hh : 0 < halfRoot := by unfold halfRoot; positivity
    nlinarith [halfRoot_sq]
  have hb : covAmp t 0 = halfRoot := by rw [← he, covAmp, ionicAmp, free_split ht, sub_zero]
  ext i
  fin_cases i <;> norm_num [symVec, parityRows, hb, he, ← sq, halfRoot_sq]

end
end Dimer

end DFT.Lattice.Bridge.Ensemble
