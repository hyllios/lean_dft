/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import ForMathlib.Analysis.ODE.EnergyBounds

/-!
# Grönwall for a series of mode energies (replacement of the Lions–Magenes step)

The energy of Lemma 3.10 of arXiv:2611.22942 is a series `E(t) = ∑ᵢ eᵢ(t)` of mode energies, each
differentiable in time, while `E` itself is not known to be differentiable: the paper computes
`∂ₜE` with the Lions–Magenes theorem. Here this step is replaced by the fundamental theorem of
calculus mode by mode and dominated convergence for the series of derivatives: if
`∑ᵢ |eᵢ'(t)| ≤ B` uniformly, then `E(t) = ∫₀ᵗ ∑ᵢ eᵢ'(s) ds`. With `∑ᵢ eᵢ'(t) ≤ C E(t)` and
`E(0) = 0` the primitive `F(t) = ∫₀ᵗ E` satisfies `F' = E ≤ C F`, so `F = 0` (Grönwall,
`ForMathlib.eq_zero_of_deriv_le_mul`) and then `E ≤ C F = 0`.

The derivatives `eᵢ'` are only required on the open interval and need not be measurable: they
agree there with `deriv eᵢ`, which is measurable.

All statements here are *pending approval* (`docs/AGENTS.md` §4).

## Main results

* `du_aestronglyMeasurable_tsum`: an a.e. summable series of a.e. strongly measurable real functions
  has an a.e. strongly measurable sum.
* `du_tsum_eq_zero_of_deriv`: the Grönwall argument for a series of mode energies.
-/

namespace DFT.Continuum.Torus.TDDFT

open MeasureTheory Set Filter Topology
open scoped Interval

/-- An a.e. summable series of a.e. strongly measurable real functions has an a.e. strongly
measurable sum. -/
theorem du_aestronglyMeasurable_tsum {ι α : Type*} [Countable ι] [MeasurableSpace α]
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (hs : ∀ᵐ x ∂μ, Summable fun i => f i x) :
    AEStronglyMeasurable (fun x => ∑' i, f i x) μ := by
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ι))
    (f := fun s x => ∑ i ∈ s, f i x) (fun s => ?_) ?_
  · exact Finset.aestronglyMeasurable_fun_sum s fun i _ => hf i
  · filter_upwards [hs] with x hx using hx.hasSum

/-- Almost every point of `(0, t]`, `t ≤ T`, lies in `(0, T)`. -/
theorem du_ae_mem_Ioo {T t : ℝ} (ht : t ≤ T) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ioc 0 t → x ∈ Ioo 0 T := by
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ T := by
    rw [ae_iff]; simp
  filter_upwards [hne] with x hx hxt
  exact ⟨hxt.1, lt_of_le_of_ne (hxt.2.trans ht) hx⟩

/-- Almost every point of `[0, t]`, `t ≤ T`, lies in `(0, T)`. -/
theorem du_ae_mem_Ioo_of_Icc {T t : ℝ} (ht : t ≤ T) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Icc 0 t → x ∈ Ioo 0 T := by
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
    rw [ae_iff]; simp
  filter_upwards [hne, du_ae_mem_Ioo ht] with x hx0 hx hxt
  exact hx ⟨lt_of_le_of_ne hxt.1 (Ne.symm hx0), hxt.2⟩

/-- A function a.e. strongly measurable on `(0, T]` and bounded on `(0, T)` is integrable on
`[0, t]` for `0 ≤ t ≤ T`. -/
theorem du_intervalIntegrable_of_bdd {T t B : ℝ} (ht : t ∈ Icc 0 T) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Ioc 0 T))) (hB : ∀ x ∈ Ioo 0 T, ‖g x‖ ≤ B) :
    IntervalIntegrable g volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
  refine ⟨hg.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc le_rfl ht.2) le_rfl),
    HasFiniteIntegral.restrict_of_bounded B measure_Ioc_lt_top ?_⟩
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [du_ae_mem_Ioo ht.2] with x hx hxt using hB x (hx hxt)

/-- **Grönwall for a series of mode energies.** Let `eᵢ ≥ 0` be continuous on `[0, T]` with
`eᵢ(0) = 0` and derivative `φᵢ` on `(0, T)`, such that `∑ᵢ |φᵢ(t)| ≤ B` and
`∑ᵢ φᵢ(t) ≤ C E(t)`, `E(t) = ∑ᵢ eᵢ(t)`. Then `E = 0` on `[0, T]`. -/
theorem du_tsum_eq_zero_of_deriv {ι : Type*} [Countable ι] {e φ : ι → ℝ → ℝ} {T C B : ℝ}
    (hcont : ∀ i, ContinuousOn (e i) (Icc 0 T))
    (hderiv : ∀ i, ∀ t ∈ Ioo 0 T, HasDerivAt (e i) (φ i t) t)
    (h0 : ∀ i, e i 0 = 0) (hnonneg : ∀ i, ∀ t ∈ Icc 0 T, 0 ≤ e i t)
    (hφsum : ∀ t ∈ Ioo 0 T, Summable fun i => ‖φ i t‖)
    (hφbdd : ∀ t ∈ Ioo 0 T, ∑' i, ‖φ i t‖ ≤ B)
    (hle : ∀ t ∈ Ioo 0 T, ∑' i, φ i t ≤ C * ∑' i, e i t) :
    ∀ t ∈ Icc 0 T, ∑' i, e i t = 0 := by
  intro t₀ ht₀
  have hT0 : 0 ≤ T := ht₀.1.trans ht₀.2
  set d : ι → ℝ → ℝ := fun i => deriv (e i) with hd_def
  have hd : ∀ i, ∀ t ∈ Ioo 0 T, d i t = φ i t := fun i t ht => (hderiv i t ht).deriv
  have hdm : ∀ i, AEStronglyMeasurable (d i) (volume.restrict (Ioc 0 T)) := fun i =>
    (stronglyMeasurable_deriv (e i)).aestronglyMeasurable
  have hdsum : ∀ t ∈ Ioo 0 T, Summable fun i => ‖d i t‖ := fun t ht =>
    (hφsum t ht).congr fun i => by rw [hd i t ht]
  have hdbdd : ∀ t ∈ Ioo 0 T, ∑' i, ‖d i t‖ ≤ B := fun t ht =>
    (tsum_congr fun i => by rw [hd i t ht]).trans_le (hφbdd t ht)
  have hIoc : ∀ᵐ x ∂(volume.restrict (Ioc 0 T)), x ∈ Ioo 0 T := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact du_ae_mem_Ioo le_rfl
  -- the sum of the derivatives
  set Φ : ℝ → ℝ := fun x => ∑' i, d i x with hΦ_def
  set Φa : ℝ → ℝ := fun x => ∑' i, ‖d i x‖ with hΦa_def
  have hΦm : AEStronglyMeasurable Φ (volume.restrict (Ioc 0 T)) :=
    du_aestronglyMeasurable_tsum hdm (by
      filter_upwards [hIoc] with x hx using (hdsum x hx).of_norm)
  have hΦam : AEStronglyMeasurable Φa (volume.restrict (Ioc 0 T)) :=
    du_aestronglyMeasurable_tsum (fun i => (hdm i).norm) (by
      filter_upwards [hIoc] with x hx using hdsum x hx)
  have hΦb : ∀ x ∈ Ioo 0 T, ‖Φ x‖ ≤ B := fun x hx =>
    (norm_tsum_le_tsum_norm (hdsum x hx)).trans (hdbdd x hx)
  have hΦab : ∀ x ∈ Ioo 0 T, ‖Φa x‖ ≤ B := fun x hx => by
    rw [Real.norm_of_nonneg (tsum_nonneg fun i => norm_nonneg _)]
    exact hdbdd x hx
  -- `E(t) = ∫₀ᵗ Φ`
  set E : ℝ → ℝ := fun t => ∑' i, e i t with hE_def
  have hEint : ∀ t ∈ Icc 0 T, E t = ∫ x in (0 : ℝ)..t, Φ x := by
    intro t ht
    have hftc : ∀ i, ∫ x in (0 : ℝ)..t, d i x = e i t := fun i => by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        ((hcont i).mono (Icc_subset_Icc le_rfl ht.2))
        (fun x hx => (hderiv i x ⟨hx.1, hx.2.trans_le ht.2⟩).congr_deriv
          (hd i x ⟨hx.1, hx.2.trans_le ht.2⟩).symm)
        (du_intervalIntegrable_of_bdd ht (hdm i) fun x hx => by
          rw [hd i x hx]
          exact (hφsum x hx).le_tsum i (fun j _ => norm_nonneg _) |>.trans (hφbdd x hx)),
        h0 i, sub_zero]
    have hmem : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ι (0 : ℝ) t → x ∈ Ioo 0 T := by
      filter_upwards [du_ae_mem_Ioo ht.2] with x hx hxt
      rw [uIoc_of_le ht.1] at hxt
      exact hx hxt
    have hsumd := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
      (a := 0) (b := t) (F := d) (f := Φ) (fun i x => ‖d i x‖)
      (fun i => (stronglyMeasurable_deriv (e i)).aestronglyMeasurable)
      (fun i => ae_of_all _ fun x _ => le_rfl)
      (by filter_upwards [hmem] with x hx hxt using hdsum x (hx hxt))
      (du_intervalIntegrable_of_bdd ht hΦam hΦab)
      (by filter_upwards [hmem] with x hx hxt using ((hdsum x (hx hxt)).of_norm).hasSum)
    simp only [hftc] at hsumd
    exact hsumd.tsum_eq
  have hΦint : IntervalIntegrable Φ volume 0 T :=
    du_intervalIntegrable_of_bdd ⟨hT0, le_rfl⟩ hΦm hΦb
  have hEc : ContinuousOn E (Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := T)
      (f := Φ) (by
        rw [uIcc_of_le hT0]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT0).mp hΦint)
    rw [uIcc_of_le hT0] at h
    exact h.congr fun t ht => hEint t ht
  have hE0 : ∀ t ∈ Icc 0 T, 0 ≤ E t := fun t ht => tsum_nonneg fun i => hnonneg i t ht
  have hEii : ∀ t ∈ Icc 0 T, IntervalIntegrable E volume 0 t := fun t ht =>
    (hEc.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
  -- `E ≤ C ∫₀ᵗ E`
  set F : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..t, E x with hF_def
  have hEF : ∀ t ∈ Icc 0 T, E t ≤ C * F t := by
    intro t ht
    rw [hEint t ht, hF_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_ae_restrict ht.1
      (du_intervalIntegrable_of_bdd ht hΦm hΦb) ((hEii t ht).const_mul C) ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [du_ae_mem_Ioo_of_Icc ht.2] with x hx hxt
    have hx' := hx hxt
    calc Φ x = ∑' i, φ i x := tsum_congr fun i => hd i x hx'
      _ ≤ C * E x := hle x hx'
  have hFc : ContinuousOn F (Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := T)
      (f := E) (by rw [uIcc_of_le hT0]; exact hEc.integrableOn_Icc)
    rwa [uIcc_of_le hT0] at h
  have hF' : ∀ t ∈ Ico 0 T, HasDerivWithinAt F (E t) (Ici t) t := by
    intro t ht
    have hmem : Icc 0 T ∈ 𝓝[>] t :=
      mem_of_superset (Ioo_mem_nhdsGT ht.2)
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc ht.1 le_rfl))
    exact intervalIntegral.integral_hasDerivWithinAt_right (hEii t (Ico_subset_Icc_self ht))
      ((hEc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t).filter_mono
        (nhdsWithin_le_of_mem hmem))
      ((hEc t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin hmem)
  have hFz := ForMathlib.eq_zero_of_deriv_le_mul hFc hF'
    (fun t ht => hEF t (Ico_subset_Icc_self ht))
    (fun t ht => intervalIntegral.integral_nonneg ht.1 fun u hu => hE0 u ⟨hu.1, hu.2.trans ht.2⟩)
    intervalIntegral.integral_same
  have hfin := hEF t₀ ht₀
  rw [hFz t₀ ht₀, mul_zero] at hfin
  exact le_antisymm hfin (hE0 t₀ ht₀)

end DFT.Continuum.Torus.TDDFT
