/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import DFT.Lattice.KohnSham.Hartree
import QM.ManyBody.QuasiFreeNumber
import QM.ManyBody.Spin

/-!
# Spin scaling of lattice exchange

For a collinear quasi-free state the interaction expectation minus the Hartree energy
depends on the squared moduli of the two same-spin one-body matrices. Duplicating one
block gives an unpolarized state at twice that spin density.

## Main results

* `collinearExchange_eq` gives the exchange formula for a spin-independent pair interaction.
* `collinearExchange_spin_scaling` expresses exchange as the average of the two
  unpolarized exchanges, including fractional quasi-free occupations.
-/

namespace DFT.Lattice.KohnSham

open Matrix QM.ManyBody

variable {M : ℕ}
local notation "Orb[" n "]" => Matrix (Fin n) (Fin n) ℂ

/-- Spin-diagonal one-body matrix in the Fock-space ordering of the spin modes. -/
def collinearRDM (A B : Orb[M]) : Orb[M + M] :=
  (Matrix.fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

private lemma hermitian_collinearRDM {A B : Orb[M]} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (collinearRDM A B).IsHermitian :=
  (hA.fromBlocks (B := 0) (C := 0) (by simp) hB).submatrix _

/-- Total site occupation, counting both spin modes. -/
private def siteNumber (i : Fin M) : FockOp (M + M) := num (upM i) + num (dnM i)

/-- The exchange of the collinear quasi-free state, evaluated by subtracting the classical
Hartree energy from the weighted expectation of site occupation products.
Hermitian blocks with occupations in `[0,1]` give normalized quasi-free density matrices. -/
noncomputable def collinearExchange (U : PairInteraction (Fin M)) {A B : Orb[M]}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j, U.weight i j *
    ((quasiFree (hermitian_collinearRDM hA hB) * (siteNumber i * siteNumber j)).trace).re
    - hartreeEnergy U (fun i => (A i i).re + (B i i).re)

private lemma distinct_mode_moment {n : ℕ} {G : Orb[n]} (hG : G.IsHermitian)
    {i j : Fin n} (hij : i ≠ j) :
    (quasiFree hG * (num i * num j)).trace.re =
      (G i i).re * (G j j).re - ‖G i j‖ ^ 2 := by
  rw [trace_quasiFree_num_mul, ite_eq_right hij, zero_add, Complex.sub_re]
  have hdiag : (G i i * G j j).re = (G i i).re * (G j j).re := by
    rw [← hG.coe_re_apply_self i, ← hG.coe_re_apply_self j]
    simp
  rw [hdiag, ← hG.apply j i]
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma site_moment {A B : Orb[M]} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {i j : Fin M} (hij : i ≠ j) :
    (quasiFree (hermitian_collinearRDM hA hB) * (siteNumber i * siteNumber j)).trace.re =
      ((A i i).re + (B i i).re) * ((A j j).re + (B j j).re) -
        (‖A i j‖ ^ 2 + ‖B i j‖ ^ 2) := by
  simp only [siteNumber, add_mul, mul_add, trace_add, Complex.add_re]
  rw [distinct_mode_moment _ (upM_injective.ne hij), distinct_mode_moment _ (upM_ne_dnM i j),
    distinct_mode_moment _ (upM_ne_dnM j i).symm, distinct_mode_moment _ (dnM_injective.ne hij)]
  simp only [collinearRDM, submatrix_apply, upM, dnM, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd]
  simp
  ring

/-- Only equal spins contribute to exchange after Hartree subtraction. -/
theorem collinearExchange_eq (U : PairInteraction (Fin M)) {A B : Orb[M]}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    collinearExchange U hA hB =
      -(1 / 2 * ∑ i, ∑ j, U.weight i j * (‖A i j‖ ^ 2 + ‖B i j‖ ^ 2)) := by
  rw [collinearExchange, hartreeEnergy, ← mul_sub, ← mul_neg, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i = j
  · subst j
    simp [U.zero_diag]
  · rw [site_moment hA hB hij]
    ring

/-- Oliver–Perdew spin scaling for a collinear lattice quasi-free state. -/
theorem collinearExchange_spin_scaling (U : PairInteraction (Fin M)) {A B : Orb[M]}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    collinearExchange U hA hB =
      (collinearExchange U hA hA + collinearExchange U hB hB) / 2 := by
  simp only [collinearExchange_eq, mul_add, Finset.sum_add_distrib]
  ring

end DFT.Lattice.KohnSham
