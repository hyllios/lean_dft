/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Collective.Bare
import QM.Finite.Ensemble.Response

/-!
# Free-energy comparison for a pinned number sector

The completed squares control each eigenvalue. The thermal
correction is bounded by the logarithm of the sector dimension
divided by inverse temperature.

## Main results

* `lower_free` is the finite-size lower bound.
* `secant` bounds energy differences by the source expectation.
-/

namespace DFT.Lattice.Bridge.Collective

noncomputable section
open Matrix QM.ManyBody Finset HardCore

variable {L : ℕ}
open Real QM.Finite
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

variable (m : Level L) {β : ℝ} (hb : 0 < β)

lemma eigen_bound (h : ℝ) (i : Level L) :
    -(L : ℝ) * h^2 ≤ (model_herm m h).eigenvalues i := by
  have he : algebraMap ℝ (Small L) (-(L : ℝ) * h^2) ≤ model m h := by
    rw [Matrix.le_iff,Algebra.algebraMap_eq_smul_one,← Complex.coe_smul,
      Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_natCast,Complex.ofReal_pow,
      neg_mul,neg_smul,sub_neg_eq_add]
    exact cost m h
  rw [algebraMap_le_iff_le_spectrum (model_herm m h).isSelfAdjoint,
    (model_herm m h).spectrum_real_eq_range_eigenvalues] at he
  exact he _ ⟨i,rfl⟩

include hb in
theorem lower_free (h : ℝ) :
    -(L : ℝ)*h^2 - log (L+1 : ℝ)/β ≤ freeEnergy (model m h) β := by
  have he : partitionFn (model m h) β ≤ (L+1 : ℝ)*exp (β*L*h^2) := by
    rw [partitionFn_eq_sum_eigenvalues (model_herm m h)]
    calc
      _ ≤ ∑ _i : Level L, exp (β*L*h^2) := by
        apply sum_le_sum
        intro i _
        apply exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_left (eigen_bound m h i) hb.le]
      _ = _ := by simp [Level]
  have hl := log_le_log (partitionFn_pos (model_herm m h) β) he
  rw [log_mul (by positivity) (exp_pos _).ne',log_exp] at hl
  rw [freeEnergy]
  field_simp
  linarith

include hb in
theorem secant (h t : ℝ) :
    freeEnergy (model m t) β ≤ freeEnergy (model m h) β +
      L*(h-t)*(2*magnet m β h) := by
  have he : model m t - model m h = ((L : ℂ)*((h : ℂ)-t)) • B L := by
    unfold model
    module
  have hp := peierls_bogoliubov (model_herm m t) (model_herm m h) hb
  rw [he,Matrix.mul_smul,trace_smul,smul_eq_mul,← Complex.ofReal_sub,
    ← Complex.ofReal_natCast,← Complex.ofReal_mul,Complex.re_ofReal_mul] at hp
  rw [magnet,mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact hp

include hb in
lemma free_le_zero (h : ℝ) : freeEnergy (model m h) β ≤ 0 := by
  have hh := secant m hb 0 h
  rw [bare_response] at hh
  linarith [bare_nonpos m β hb]

end

end DFT.Lattice.Bridge.Collective
