/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Schrodinger.Dirac.Operator
import Mathlib.Analysis.Fourier.LpSpace

/-! # Spinor Fourier identities in cycles per unit length -/

noncomputable section

open MeasureTheory Filter Set Topology SchwartzMap LineDeriv
open scoped SchwartzMap InnerProductSpace ContDiff LineDeriv Real FourierTransform ComplexConjugate

namespace QM.Schrodinger.Dirac

lemma fourier_J (f : Test) : 𝓕 (J f) = J (𝓕 f) := f.toLp_fourier_eq

lemma pl_norm (f : Test) : ‖J f‖ ^ 2 = ∫ ξ, ‖𝓕 f ξ‖ ^ 2 := by
  rw [← norm_J, ← fourier_J, Lp.norm_fourier_eq]

lemma pl_inner (f g : Test) :
    ⟪J f, J g⟫_ℂ = ∫ ξ, ⟪𝓕 f ξ, 𝓕 g ξ⟫_ℂ := by
  rw [← Lp.inner_fourier_eq, fourier_J, fourier_J, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ae_J (𝓕 f), ae_J (𝓕 g)] with ξ a b
  rw [a, b]

lemma fourier_matrix (L : S →L[ℂ] S) (f : Test) (ξ : X) :
    𝓕 (postcompCLM L f) ξ = L (𝓕 f ξ) := by
  rw [fourier_coe, fourier_coe, Real.fourier_eq, Real.fourier_eq,
    ← L.integral_comp_comm ((Real.fourierIntegral_convergent_iff ξ).mpr f.integrable)]
  simp [Circle.smul_def]

/-- Physical momentum, with ℏ = 1. -/
def p (ξ : X) (j : Fin 3) : ℝ := 2 * π * ⟪ξ, e j⟫_ℝ

lemma fourier_diff (f : Test) (ξ : X) (j : Fin 3) :
    𝓕 (∂_{e j} f) ξ = (Complex.I * p ξ j) • 𝓕 f ξ := by
  have ht : Function.HasTemperateGrowth (fun x ↦ ⟪x, e j⟫_ℝ) := by fun_prop
  rw [fourier_lineDerivOp_eq, smul_apply, smulLeftCLM_apply_apply ht,
    ← Complex.coe_smul, smul_smul]
  congr 1
  unfold p
  push_cast
  ring

lemma p_sq (ξ : X) : ∑ j, (p ξ j) ^ 2 = (2 * π) ^ 2 * ‖ξ‖ ^ 2 := by
  simp_rw [p, mul_pow, ← Finset.mul_sum]
  congr 1
  exact (EuclideanSpace.basisFun (Fin 3) ℝ).sum_sq_inner_left ξ

end QM.Schrodinger.Dirac
end
