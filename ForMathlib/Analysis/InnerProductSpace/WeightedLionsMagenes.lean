/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import ForMathlib.MeasureTheory.Integral.IntervalIntegral.PrimitiveParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The Lions–Magenes energy identity for a diagonal Hilbert triple

## Main results

* `weighted_lions_magenes_energy` integrates the dual pairing for a weak time derivative
  between oppositely weighted L² spaces. Both time norms need only be square integrable.
  (statement pending approval)
-/

namespace ForMathlib

open Set MeasureTheory Filter Complex
open scoped ComplexConjugate

private theorem scalar_energy {t : ℝ} (ht : 0 ≤ t) (u v : ℝ → ℂ)
    (hv : IntervalIntegrable v volume 0 t)
    (hu : ∀ s ∈ Icc 0 t, u s = u 0 + ∫ r in (0 : ℝ)..s, v r) :
    ‖u t‖ ^ 2 - ‖u 0‖ ^ 2 = ∫ s in (0 : ℝ)..t, 2 * (conj (u s) * v s).re := by
  have h := intervalIntegral_inner_primitives ht u v u v hv hv hu hu
  have he (s : ℝ) : inner ℂ (v s) (u s) + inner ℂ (u s) (v s) =
      ((2 * (conj (u s) * v s).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  simp only [he, intervalIntegral.integral_ofReal, inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  push_cast
  exact h

/-- Lions–Magenes at the L² pivot. The velocity is a distributional time derivative, specified
by the absolutely continuous representatives of its scalar coordinates. Opposite weights give
the V–V* pairing. The energy identity uses only square integrability of the two time norms. -/
theorem weighted_lions_magenes_energy
    {ι : Type*} [Countable ι] {t : ℝ} (ht : 0 ≤ t) (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (u v : ℝ → ι → ℂ)
    (hv : ∀ i, IntervalIntegrable (fun r => v r i) volume 0 t)
    (hu : ∀ s ∈ Icc 0 t, ∀ i, u s i = u 0 i + ∫ r in (0 : ℝ)..s, v r i)
    (h0 : Summable fun i => ‖u 0 i‖ ^ 2) (hend : Summable fun i => ‖u t i‖ ^ 2)
    (hV : ∀ᵐ s ∂volume.restrict (Ioc 0 t), Summable fun i => w i * ‖u s i‖ ^ 2)
    (hdual : ∀ᵐ s ∂volume.restrict (Ioc 0 t), Summable fun i => (w i)⁻¹ * ‖v s i‖ ^ 2)
    (hVi : IntervalIntegrable (fun s => ∑' i, w i * ‖u s i‖ ^ 2) volume 0 t)
    (hduali : IntervalIntegrable (fun s => ∑' i, (w i)⁻¹ * ‖v s i‖ ^ 2) volume 0 t) :
    (∑' i, ‖u t i‖ ^ 2) - (∑' i, ‖u 0 i‖ ^ 2) =
      ∫ s in (0 : ℝ)..t, ∑' i, 2 * (conj (u s i) * v s i).re
  := by
  let μ := volume.restrict (Ioc (0 : ℝ) t)
  let rate (i : ι) (s : ℝ) := 2 * (conj (u s i) * v s i).re
  let majorant (i : ι) (s : ℝ) := w i * ‖u s i‖ ^ 2 + (w i)⁻¹ * ‖v s i‖ ^ 2
  have hm (i : ι) : AEStronglyMeasurable (rate i) μ := by
    have hc := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := t)
      (f := fun s => v s i) (μ := volume) (by
        rw [uIcc_of_le ht]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht).1 (hv i))
    rw [uIcc_of_le ht] at hc
    have huc : ContinuousOn (fun s => u s i) (Icc 0 t) :=
      (continuousOn_const.add hc).congr fun s hs => hu s hs i
    have hmeas : AEStronglyMeasurable (fun s => u s i) μ :=
      (huc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    exact aestronglyMeasurable_const.mul
      (Complex.continuous_re.comp_aestronglyMeasurable
        ((Complex.continuous_conj.comp_aestronglyMeasurable hmeas).mul (hv i).1.1))
  have hle i s : ‖rate i s‖ ≤ majorant i s := by
    have hab := Complex.abs_re_le_norm (conj (u s i) * v s i)
    rw [norm_mul, Complex.norm_conj] at hab
    dsimp only [rate]
    rw [Real.norm_eq_abs, abs_mul, abs_two]
    dsimp only [majorant]
    have hi := hw i
    calc _ ≤ 2 * ‖u s i‖ * ‖v s i‖ := by linarith
      _ ≤ _ := by
        apply (mul_le_mul_iff_right₀ hi).mp
        field_simp
        nlinarith [sq_nonneg (w i * ‖u s i‖ - ‖v s i‖)]
  have hs : ∀ᵐ s ∂μ, Summable fun i => majorant i s := by
    filter_upwards [hV, hdual] with s hs hs'
    exact hs.add hs'
  have hi : Integrable (fun s => ∑' i, majorant i s) μ := by
    refine (hVi.1.add hduali.1).congr ?_
    filter_upwards [hV, hdual] with s hs hs'
    exact (hs.tsum_add hs').symm
  have hsum := hasSum_integral_of_dominated_convergence majorant hm
    (fun i => ae_of_all _ (hle i)) hs hi (f := fun s => ∑' i, rate i s) (by
      filter_upwards [hs] with s hs
      exact (Summable.of_norm_bounded hs (fun i => hle i s)).hasSum)
  have hcoord (i : ι) : (∫ s, rate i s ∂μ) = ‖u t i‖ ^ 2 - ‖u 0 i‖ ^ 2 := by
    simpa only [μ, intervalIntegral.integral_of_le ht] using
      (scalar_energy ht (fun s => u s i) (fun s => v s i) (hv i) (fun s hs => hu s hs i)).symm
  rw [intervalIntegral.integral_of_le ht, ← hsum.tsum_eq, tsum_congr hcoord, hend.tsum_sub h0]

end ForMathlib
