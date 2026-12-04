/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Analysis.Matrix.Order
import ForMathlib.Analysis.Matrix.Spectrum
import QM.ManyBody.QuasiFreeMixed
import QM.ManyBody.RDM2

/-!
# Particle-number fluctuations in mixed quasi-free states

## Main results

* `numberVariance_quasiFree` and `numberVariance_quasiFree_eigenvalues` compute the variance
  from the one-body matrix and from the natural occupations.
* `quasiFree_fixedNumber_iff`: at integer trace, the quasi-free state has range in the
  corresponding particle-number sector exactly when its one-body matrix is a projection.
-/

namespace QM.ManyBody

open Matrix Finset
open scoped ComplexOrder MatrixOrder

variable {M : ℕ} {γ : Matrix (Fin M) (Fin M) ℂ}

/-- The particle-number variance of a Fock-space density matrix. -/
noncomputable def numberVariance (ρ : FockOp M) : ℝ :=
  ((ρ * numTot ^ 2).trace - (ρ * numTot).trace ^ 2).re

/-- The expected particle number equals the trace of the one-body matrix. -/
theorem trace_quasiFree_numTot (hγ : γ.IsHermitian) :
    (quasiFree hγ * numTot).trace = γ.trace := by
  rw [numTot, Matrix.mul_sum, trace_sum]
  exact Finset.sum_congr rfl fun i _ => rdm1_quasiFree hγ i i

private lemma trace_quasiFree_num_mul (hγ : γ.IsHermitian) (i j : Fin M) :
    (quasiFree hγ * (num i * num j)).trace =
      (if i = j then γ i i else 0) + (γ i i * γ j j - γ i j * γ j i) := by
  by_cases hij : i = j
  · subst j
    rw [num_mul_num]
    simpa only [num, ite_true, sub_self, add_zero] using rdm1_quasiFree hγ i i
  · have hc : num j * ann i = ann i * num j := by simpa [Ne.symm hij] using num_mul_ann j i
    have h := wick_quasiFree hγ ![i, j] ![i, j]
    rw [det_fin_two] at h
    simp only [of_apply, cons_val_zero, cons_val_one] at h
    change (quasiFree hγ * ((cre i * (cre j * 1)) * ((1 * ann j) * ann i))).trace = _ at h
    have hop : num i * num j = (cre i * cre j) * (ann j * ann i) := calc
      _ = cre i * (ann i * num j) := mul_assoc _ _ _
      _ = cre i * ((cre j * ann j) * ann i) := by rw [← hc]; rfl
      _ = _ := by simp only [mul_assoc]
    simpa only [hop, ite_eq_right hij, zero_add, mul_one, one_mul] using h

private lemma quasiFree_number_moments (hγ : γ.IsHermitian) :
    (quasiFree hγ * numTot ^ 2).trace - (quasiFree hγ * numTot).trace ^ 2 =
      (γ * (1 - γ)).trace := by
  have hprod : ∑ i, ∑ j, γ i i * γ j j = γ.trace ^ 2 := by
    rw [pow_two, trace, Finset.sum_mul_sum]
    rfl
  rw [trace_quasiFree_numTot, pow_two, numTot, Finset.sum_mul_sum]
  simp only [Matrix.mul_sum, trace_sum, trace_quasiFree_num_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, mem_univ, ite_true]
  rw [hprod, Matrix.mul_sub, mul_one, trace_sub]
  change γ.trace + (γ.trace ^ 2 - (γ * γ).trace) - γ.trace ^ 2 = _
  ring

/-- Wick's two-mode formula gives the particle-number variance as the trace of `γ (1 - γ)`. -/
theorem numberVariance_quasiFree (hγ : γ.IsHermitian) :
    numberVariance (quasiFree hγ) = (γ * (1 - γ)).trace.re :=
  congrArg Complex.re (quasiFree_number_moments hγ)

/-- In natural orbitals each occupation contributes `n_k (1 - n_k)` to the variance. -/
theorem numberVariance_quasiFree_eigenvalues (hγ : γ.IsHermitian) :
    numberVariance (quasiFree hγ) = ∑ k, hγ.eigenvalues k * (1 - hγ.eigenvalues k) := by
  rw [numberVariance_quasiFree, Matrix.mul_sub, mul_one, trace_sub,
    hγ.trace_mul_eq_sum, hγ.trace_eq_sum_eigenvalues]
  simp only [hγ.mulVec_eigenvectorBasis, dotProduct_smul, hγ.star_dotProduct_eigenvectorBasis,
    RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul, mul_one,
    Complex.sub_re, Complex.re_sum]
  change (∑ k, ((hγ.eigenvalues k : ℂ)).re) -
    (∑ k, ((hγ.eigenvalues k : ℂ) * (hγ.eigenvalues k : ℂ)).re) = _
  simp only [← Complex.ofReal_mul, Complex.ofReal_re, mul_sub, mul_one, Finset.sum_sub_distrib]

-- A zero centered second moment puts the range of a positive state in the kernel of A.
private lemma trace_sq_zero_iff {d : Type*} [Fintype d] {ρ A : Matrix d d ℂ}
    (hρ : ρ.PosSemidef) (hA : A.IsHermitian) :
    (ρ * (A * A)).trace = 0 ↔ A * ρ = 0 := by
  classical
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hρ.nonneg
  rw [star_eq_conjTranspose, mul_self_mul_conjTranspose_eq_zero]
  have htrace : (B * Bᴴ * (A * A)).trace = ((A * B)ᴴ * (A * B)).trace := by
    rw [mul_assoc B Bᴴ, trace_mul_comm B (Bᴴ * (A * A))]
    simp only [conjTranspose_mul, hA.eq, mul_assoc]
  rw [htrace, trace_conjTranspose_mul_self_eq_zero_iff]

private lemma trace_centered_square {d : Type*} [Fintype d] [DecidableEq d]
    (ρ X : Matrix d d ℂ) (c : ℂ) (hmean : (ρ * X).trace = c) (hnorm : ρ.trace = 1) :
    (ρ * ((X - c • 1) * (X - c • 1))).trace = (ρ * X ^ 2).trace - c ^ 2 := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul,
    trace_sub, trace_smul, smul_eq_mul, hmean, hnorm, pow_two]
  ring

/-- At mean particle number `N`, the quasi-free density matrix has range in the `N`-particle
sector if and only if its one-body density matrix is idempotent. -/
theorem quasiFree_fixedNumber_iff (h0 : γ.PosSemidef) (h1 : (1 - γ).PosSemidef)
    {N : ℕ} (hN : γ.trace = (N : ℂ)) :
    numTot * quasiFree h0.1 = (N : ℂ) • quasiFree h0.1 ↔ γ * γ = γ := by
  let ρ := quasiFree h0.1
  let A : FockOp M := numTot - (N : ℂ) • 1
  obtain ⟨hρ, hnorm⟩ := quasiFree_isDensityMatrix h0 h1
  have hmean : (ρ * numTot).trace = (N : ℂ) := (trace_quasiFree_numTot h0.1).trans hN
  have hA : A.IsHermitian := numTot_isHermitian.sub (by simp [Matrix.IsHermitian])
  have hcenter : (ρ * (A * A)).trace = (γ * (1 - γ)).trace := by
    rw [← quasiFree_number_moments h0.1]
    change _ = (ρ * numTot ^ 2).trace - (ρ * numTot).trace ^ 2
    rw [hmean]
    exact trace_centered_square ρ numTot (N : ℂ) hmean hnorm
  have hpos : (γ * (1 - γ)).PosSemidef :=
    (Commute.mul_nonneg h0.nonneg h1.nonneg
      ((Commute.one_right γ).sub_right (Commute.refl γ))).posSemidef
  calc
    _ ↔ A * ρ = 0 := by simp [A, Matrix.sub_mul, sub_eq_zero, ρ]
    _ ↔ (ρ * (A * A)).trace = 0 := (trace_sq_zero_iff hρ hA).symm
    _ ↔ γ * (1 - γ) = 0 := by rw [hcenter, hpos.trace_eq_zero_iff]
    _ ↔ _ := by rw [Matrix.mul_sub, mul_one, sub_eq_zero, eq_comm]

end QM.ManyBody
