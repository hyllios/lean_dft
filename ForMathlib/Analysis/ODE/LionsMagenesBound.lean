/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import ForMathlib.Analysis.InnerProductSpace.WeightedLionsMagenes
import ForMathlib.Analysis.ODE.DampedGronwall

/-!
# Bounded trajectories in a weighted Hilbert triple

## Main results

* `weighted_lions_magenes_of_uniform_deriv` applies the weak energy identity when
  the coefficient derivatives and uniform bounds in the dual scales are known.
  (statement pending approval)
-/

namespace ForMathlib

open MeasureTheory Filter Set Topology
open scoped ComplexConjugate
open DFT.Continuum.Torus.TDDFT (du_aestronglyMeasurable_tsum du_ae_mem_Ioo)

/-- Apply the weak energy identity on every subinterval to bounded V and V* trajectories
whose Fourier coefficients have classical time derivatives. -/
theorem weighted_lions_magenes_of_uniform_deriv
    {ι : Type*} [Countable ι] {T A B : ℝ} (hT : 0 ≤ T)
    (w : ι → ℝ) (hw : ∀ i, 1 ≤ w i) (u v : ℝ → ι → ℂ)
    (hd : ∀ i, ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => u s i) (v t i) (Icc 0 T) t)
    (hV : ∀ t ∈ Icc 0 T, Summable (fun i => w i * ‖u t i‖ ^ 2) ∧
      (∑' i, w i * ‖u t i‖ ^ 2) ≤ A)
    (hD : ∀ t ∈ Icc 0 T, Summable (fun i => (w i)⁻¹ * ‖v t i‖ ^ 2) ∧
      (∑' i, (w i)⁻¹ * ‖v t i‖ ^ 2) ≤ B) :
    let rate := fun s => ∑' i, 2 * (conj (u s i) * v s i).re
    (∀ t ∈ Icc 0 T, Summable fun i => 2 * (conj (u t i) * v t i).re) ∧
      IntervalIntegrable rate volume 0 T ∧
      ∀ t ∈ Icc 0 T, (∑' i, ‖u t i‖ ^ 2) - (∑' i, ‖u 0 i‖ ^ 2) = ∫ s in (0 : ℝ)..t, rate s
  := by
  let μ := volume.restrict (Ioc (0 : ℝ) T)
  let rate i s := 2 * (conj (u s i) * v s i).re
  let U i s := w i * ‖u s i‖ ^ 2
  let V i s := (w i)⁻¹ * ‖v s i‖ ^ 2
  have hw' i := zero_lt_one.trans_le (hw i)
  have hm : ∀ᵐ s ∂μ, s ∈ Icc 0 T := (ae_restrict_mem measurableSet_Ioc).mono
    (fun _ h => Ioc_subset_Icc_self h)
  have hvm (i : ι) : AEStronglyMeasurable (fun s => v s i) μ := by
    apply (stronglyMeasurable_deriv (fun s => u s i)).aestronglyMeasurable.congr
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [du_ae_mem_Ioo (le_refl T)] with s hs hs'
    have h := hs hs'
    exact ((hd i s (Ioo_subset_Icc_self h)).hasDerivAt (Icc_mem_nhds h.1 h.2)).deriv
  have hum (i : ι) : AEStronglyMeasurable (fun s => u s i) μ :=
    (show ContinuousOn (fun s => u s i) (Ioc 0 T) from
      fun s hs => ((hd i s (Ioc_subset_Icc_self hs)).mono Ioc_subset_Icc_self).continuousWithinAt
    ).aestronglyMeasurable measurableSet_Ioc
  have hU i : AEStronglyMeasurable (U i) μ := aestronglyMeasurable_const.mul ((hum i).norm.pow 2)
  have hV' i : AEStronglyMeasurable (V i) μ := aestronglyMeasurable_const.mul ((hvm i).norm.pow 2)
  have hUV (i : ι) (s : ℝ) : ‖rate i s‖ ≤ U i s + V i s := by
    have hab := Complex.abs_re_le_norm (conj (u s i) * v s i)
    rw [norm_mul, Complex.norm_conj] at hab
    dsimp only [rate, U, V]
    rw [Real.norm_eq_abs, abs_mul, abs_two]
    calc _ ≤ 2 * ‖u s i‖ * ‖v s i‖ := by linarith
      _ ≤ _ := by
        apply (mul_le_mul_iff_right₀ (hw' i)).mp
        have hi := hw' i
        field_simp
        nlinarith [sq_nonneg (w i * ‖u s i‖ - ‖v s i‖)]
  have hrs s (hs : s ∈ Icc 0 T) : Summable fun i => ‖rate i s‖ :=
    Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => hUV i s)
      ((hV s hs).1.add (hD s hs).1)
  have hbound {f : ι → ℝ → ℝ} {B : ℝ}
      (h : ∀ i, AEStronglyMeasurable (f i) μ) (hp : ∀ i s, 0 ≤ f i s)
      (hs : ∀ s ∈ Icc 0 T, Summable (fun i => f i s) ∧ (∑' i, f i s) ≤ B) :
      Integrable (fun s => ∑' i, f i s) μ :=
    (integrable_const B).mono' (du_aestronglyMeasurable_tsum h (hm.mono fun s hs' => (hs s hs').1))
      (hm.mono fun s hs' => by
        rw [Real.norm_of_nonneg (tsum_nonneg fun i => hp i s)]
        exact (hs s hs').2)
  have hUi := hbound hU (fun i s => mul_nonneg (hw' i).le (sq_nonneg _)) hV
  have hDi := hbound hV' (fun i s => mul_nonneg (inv_nonneg.mpr (hw' i).le) (sq_nonneg _)) hD
  have hrm i : AEStronglyMeasurable (rate i) μ := aestronglyMeasurable_const.mul
    (Complex.continuous_re.comp_aestronglyMeasurable
      ((Complex.continuous_conj.comp_aestronglyMeasurable (hum i)).mul (hvm i)))
  have hi : Integrable (fun s => ∑' i, rate i s) μ := (hUi.add hDi).mono'
    (du_aestronglyMeasurable_tsum hrm (hm.mono fun s hs => (hrs s hs).of_norm)) (by
      filter_upwards [hm] with s hs
      exact (norm_tsum_le_tsum_norm (hrs s hs)).trans
        (((hrs s hs).tsum_le_tsum (fun i => hUV i s) ((hV s hs).1.add (hD s hs).1)).trans_eq
          ((hV s hs).1.tsum_add (hD s hs).1)))
  have hvi (i : ι) : Integrable (fun s => v s i) μ := (integrable_const (√(w i * B))).mono' (hvm i)
    (hm.mono fun s hs => by
      apply Real.le_sqrt_of_sq_le
      have h := ((hD s hs).1.le_tsum i fun j _ => mul_nonneg (inv_nonneg.mpr (hw' j).le)
        (sq_nonneg _)).trans (hD s hs).2
      exact (inv_mul_le_iff₀ (hw' i)).mp h)
  have hsub {t : ℝ} (ht : t ∈ Icc 0 T) : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
  have htime {α : Type} [NormedAddCommGroup α] {f : ℝ → α} (hi : Integrable f μ)
      {t : ℝ} (ht : t ∈ Icc 0 T) : IntervalIntegrable f volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).2
      (hi.mono_measure (Measure.restrict_mono (hsub ht) le_rfl))
  have hpr i s (hs : s ∈ Icc 0 T) : u s i = u 0 i + ∫ r in (0 : ℝ)..s, v r i := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
      (fun r hr => (hd i r ⟨hr.1, hr.2.trans hs.2⟩).continuousWithinAt.mono
        (Icc_subset_Icc_right hs.2))
      (fun r hr => (hd i r ⟨hr.1.le, hr.2.le.trans hs.2⟩).hasDerivAt
        (Icc_mem_nhds hr.1 (hr.2.trans_le hs.2)))
      (htime (hvi i) hs)]
    abel
  have hp s (hs : s ∈ Icc 0 T) : Summable fun i => ‖u s i‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun i => le_mul_of_one_le_left (sq_nonneg _) (hw i))
      (hV s hs).1
  refine ⟨fun s hs => (hrs s hs).of_norm, (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 hi,
    fun t ht => ?_⟩
  apply weighted_lions_magenes_energy ht.1 w hw' u v
    (fun i => htime (hvi i) ht)
    (fun s hs i => hpr i s ⟨hs.1, hs.2.trans ht.2⟩) (hp 0 ⟨le_rfl, hT⟩) (hp t ht)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => (hV s ⟨hs.1.le, hs.2.trans ht.2⟩).1)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => (hD s ⟨hs.1.le, hs.2.trans ht.2⟩).1)
    (htime hUi ht)
    (htime hDi ht)

end ForMathlib
