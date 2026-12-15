/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Schrodinger.Dirac.Free

/-! # The Schwartz resolvent and essential self-adjointness on punctured spinors -/

noncomputable section

open MeasureTheory Filter Set Topology SchwartzMap LineDeriv
open scoped SchwartzMap InnerProductSpace ContDiff LineDeriv Real FourierTransform ComplexConjugate

namespace QM.Schrodinger.Dirac

namespace Frame

variable (M : Frame)

theorem graph_limit (c : ℝ) (f : Test) :
    Tendsto (fun n ↦ J (M.D c (truncate f n).val)) atTop (𝓝 (J (M.D c f))) := by
  let d (n : ℕ) := (truncate f n).val - f
  have ht : Tendsto (fun n ↦ ‖J (d n)‖ ^ 2) atTop (𝓝 0) := by
    simpa [d] using ((tendsto_iff_norm_sub_tendsto_zero.mp (cutoff_strong f)).pow 2)
  have hd (i : Fin 3) : Tendsto (fun n ↦ ‖J (∂_{e i} (d n))‖ ^ 2) atTop (𝓝 0) := by
    have hsub (g : Test) : ∂_{e i} (g - f) = ∂_{e i} g - ∂_{e i} f :=
      map_sub (lineDerivOpCLM ℂ Test (e i)) g f
    simpa only [d, hsub, map_sub, zero_pow (by decide : 2 ≠ 0)] using
      ((tendsto_iff_norm_sub_tendsto_zero.mp (derivative_strong f (e i))).pow 2)
  have h : Tendsto (fun n ↦ ‖J (M.D c (d n))‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [M.norm_sq]
    simpa using (ht.const_mul (c ^ 4)).add
      ((tendsto_finsetSum Finset.univ fun i _ ↦ hd i).const_mul (c ^ 2))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, d, map_sub, Real.sqrt_zero,
    Real.sqrt_sq (norm_nonneg _)] using (Real.continuous_sqrt.tendsto 0).comp h

/-- Inverse multiplier for the square plus one. -/
def inv (c : ℝ) (ξ : X) := (energySq c ξ + 1)⁻¹

lemma inv_growth (c : ℝ) : Function.HasTemperateGrowth (inv c) := by
  let a := c ^ 4 + 1
  let b := c * (2 * π) / √a
  have ha : 0 < a := by unfold a; positivity
  have he : inv c = fun ξ : X ↦ a⁻¹ * (1 + ‖b • ξ‖ ^ 2) ^ (-1 : ℝ) := by
    funext ξ
    rw [Real.rpow_neg_one, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      ← mul_inv, inv, energySq]
    unfold b
    rw [div_pow, Real.sq_sqrt ha.le]
    congr 1
    field_simp
    unfold a
    ring
  rw [he]
  have hw : Function.HasTemperateGrowth (fun ξ : X ↦ (1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ)) := by
    fun_prop
  have hb : Function.HasTemperateGrowth (fun ξ : X ↦ b • ξ) := by fun_prop
  exact (Function.HasTemperateGrowth.const a⁻¹).mul (hw.comp hb)

theorem onto_square (c : ℝ) (f : Test) : ∃ g, M.D c (M.D c g) + g = f := by
  let g := 𝓕⁻ (smulLeftCLM S (inv c) (𝓕 f))
  refine ⟨g, ?_⟩
  have he : 𝓕 (M.D c (M.D c g) + g) = 𝓕 f := by
    ext1 ξ
    have hp : energySq c ξ + 1 ≠ 0 := by unfold energySq; positivity
    have plus (v : S) : energySq c ξ • v + v = (energySq c ξ + 1) • v := by
      rw [add_smul, one_smul]
    rw [FourierTransform.fourier_add, add_apply, M.fourier_D, M.fourier_D, M.B_twice,
      Complex.coe_smul, plus]
    unfold g
    rw [FourierTransform.fourier_fourierInv_eq, smulLeftCLM_apply_apply (inv_growth c),
      smul_smul, inv, mul_inv_cancel₀ hp, one_smul]
  simpa only [FourierTransform.fourierInv_fourier_eq] using
    congrArg (fun u : Test ↦ 𝓕⁻ u) he

/-- The free Hamiltonian on compactly supported spinors away from the origin. -/
def free (c : ℝ) := restrictOp (M.D c)

theorem essential (c : ℝ) : (M.free c).IsEssentiallySelfAdjoint :=
  essential_of_square _ (M.D_symm c) (M.graph_limit c) (M.onto_square c)

end Frame

end QM.Schrodinger.Dirac
end
