/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Schrodinger.Dirac.Symbol

/-! # The free Dirac differential operator, Fourier transform and graph norm -/

noncomputable section

open MeasureTheory Filter Set Topology SchwartzMap LineDeriv
open scoped SchwartzMap InnerProductSpace ContDiff LineDeriv Real FourierTransform ComplexConjugate

namespace QM.Schrodinger.Dirac

namespace Frame

variable (M : Frame)

/-- The differential expression on Schwartz spinors. -/
def D (c : ℝ) : Test →ₗ[ℂ] Test :=
  ((c ^ 2 : ℝ) : ℂ) • (postcompCLM M.β).toLinearMap +
    (-Complex.I * c) • ∑ j, (postcompCLM (M.α j)).toLinearMap.comp
      (lineDerivOpCLM ℂ Test (e j)).toLinearMap

lemma D_apply (c : ℝ) (f : Test) :
    M.D c f = ((c ^ 2 : ℝ) : ℂ) • postcompCLM M.β f +
      (-Complex.I * c) • ∑ j, postcompCLM (M.α j) (∂_{e j} f) := by
  simp only [D, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply]
  rfl

lemma fourier_D (c : ℝ) (f : Test) (ξ : X) :
    𝓕 (M.D c f) ξ = M.B c ξ (𝓕 f ξ) := by
  simp only [D_apply, FourierTransform.fourier_add, FourierTransform.fourier_smul,
    FourierTransform.fourier_sum, add_apply, smul_apply, sum_apply, fourier_matrix, fourier_diff,
    B, K, map_smul, Finset.smul_sum, smul_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  linear_combination -(c : ℂ) * (p ξ i : ℂ) * Complex.I_sq

lemma D_symm (c : ℝ) (f g : Test) :
    ⟪J (M.D c f), J g⟫_ℂ = ⟪J f, J (M.D c g)⟫_ℂ := by
  simp_rw [pl_inner, fourier_D, B_symm]

lemma D_density (c : ℝ) (f : Test) (ξ : X) :
    ‖𝓕 (M.D c f) ξ‖ ^ 2 = c ^ 4 * ‖𝓕 f ξ‖ ^ 2 +
      c ^ 2 * ∑ i, ‖𝓕 (∂_{e i} f) ξ‖ ^ 2 := by
  rw [M.fourier_D, B_norm, energySq, ← p_sq]
  simp only [fourier_diff, norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs]
  rw [← Finset.sum_mul]
  ring

theorem norm_sq (c : ℝ) (f : Test) :
    ‖J (M.D c f)‖ ^ 2 = c ^ 4 * ‖J f‖ ^ 2 + c ^ 2 * ∑ i, ‖J (∂_{e i} f)‖ ^ 2 := by
  simp_rw [pl_norm, M.D_density]
  have hi := fun (i : Fin 3) (_ : i ∈ Finset.univ) ↦ square_int (𝓕 (∂_{e i} f))
  rw [integral_add ((square_int _).const_mul _) ((integrable_finsetSum _ hi).const_mul _),
    integral_const_mul, integral_const_mul, integral_finsetSum _ hi]

end Frame

end QM.Schrodinger.Dirac
end
