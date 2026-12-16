/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.SpinBreaking.Doubles
import QM.ManyBody.Wavefunction.TwoDimerCID

/-!
# Disconnected doubles in the exact product

Order the paired determinants GG, DG, GD and DD as in the
full determinant calculation. The quadratic exponential term
recovers precisely the quadruple missing from the doubles space.

## Main results

* `disconnected` computes the four amplitudes of the exponential.
* `product_line` gives the full product eigenstate and checks the missing coefficient.
-/

namespace DFT.Lattice.Bridge.SpinBreaking

noncomputable section
open Real Matrix HubbardDimer
open scoped ComplexConjugate
open QM.ManyBody QM.ManyBody.TwoDimerCID

def generator (r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0,0,0,0; r,0,0,0; r,0,0,0; 0,r,r,0]

def coefficients (r : ℝ) : Fin 4 → ℝ := ![1,r,r,r^2]

lemma truncated (r : ℝ) : IsNilpotent.exp (generator r) =
    1 + generator r + (1/2 : ℝ) • (generator r ^ 2) := by
  have he : generator r ^ 3 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pow_succ,generator,Matrix.mul_apply,Fin.sum_univ_four]
  rw [IsNilpotent.exp_eq_sum he,Finset.sum_range_succ,Finset.sum_range_succ,
    Finset.sum_range_succ]
  simp [Nat.factorial,← Rat.cast_smul_eq_qsmul ℝ]

theorem disconnected (r : ℝ) :
    IsNilpotent.exp (generator r) *ᵥ ![1,0,0,0] = coefficients r := by
  rw [truncated]
  ext i
  fin_cases i <;> norm_num [generator,Matrix.mulVec,dotProduct,Matrix.smul_apply,
    Matrix.one_apply,coefficients,pow_two,Matrix.mul_apply,Fin.sum_univ_four]
  ring

lemma equations {t : ℝ} (ht : 0 < t) (U : ℝ) :
    let r := amplitude t U
    U/2-2*t+U/2*r = E0 t U ∧ U/2+(U/2+2*t)*r = E0 t U*r := by
  have hh := ccd ht U
  dsimp only at hh
  rw [similarity] at hh
  have h₀ : U/2-2*t+U/2*amplitude t U = E0 t U := congrFun hh 0
  have h₁ : residual t U (amplitude t U) = 0 := congrFun hh 1
  unfold residual at h₁
  refine ⟨h₀,?_⟩
  rw [← h₀]
  linarith

lemma four_eigen {t : ℝ} (ht : 0 < t) (U : ℝ) :
    let r := amplitude t U
    ciTwo (-2*t+U/2) (2*t+U/2) (U/2) *ᵥ coefficients r =
      (2*E0 t U) • coefficients r := by
  obtain ⟨h₀,h₁⟩ := equations ht U
  dsimp only
  generalize amplitude t U = r at *
  ext i
  fin_cases i <;> norm_num [ciTwo,Matrix.mulVec,dotProduct,Fin.sum_univ_four,coefficients]
  · linarith
  · linear_combination r*h₀ + h₁
  · linear_combination r*h₀ + h₁
  · linear_combination 2*r*h₁

theorem product_line {t U : ℝ} (ht : 0 < t) (hu : 0 < U) :
    let f := embed (IsNilpotent.exp (generator (amplitude t U)) *ᵥ ![1,0,0,0])
    action t U f = (2*E0 t U) • f ∧ f (D,D) ≠ 0 ∧ ¬ CID (D,D) := by
  dsimp only
  rw [disconnected,paired_action,four_eigen ht]
  refine ⟨?_,?_,by decide⟩
  · funext p
    simp only [embed,Pi.smul_apply,smul_eq_mul]
    split_ifs <;> simp
  · have hn : amplitude t U ≠ 0 := div_ne_zero (neg_ne_zero.mpr hu.ne') (root_pos ht U).ne'
    simp [embed,paired,coefficients,G,D,hn]

end

end DFT.Lattice.Bridge.SpinBreaking
