/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Literal.LionsMagenes
import ForMathlib.Analysis.Fourier.TorusSobolevWeakLimit
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Essential time bounds for the total-momentum state norm

On a positive closed interval the continuous H² representative attains the same
H¹₂ bound as its almost-everywhere representative. This identifies the Bochner
class used in Lemmas 3.9–3.11.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Filter MeasureTheory Set Topology
open scoped lp ENNReal

variable {D N : ℕ}

private theorem mode_continuous {Ψ : ℝ → Wf N D} {T : ℝ} (hΨ : ContHsN 2 Ψ T)
    (p : Fin N → Mom D) : ContinuousOn (fun t => Ψ t p) (Icc 0 T) := by
  intro t ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa only [Real.sqrt_zero] using (hΨ.2 t ht).sqrt)
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hm := ne_memHsN_sub (hΨ.1 u hu) (hΨ.1 t ht)
  apply Real.le_sqrt_of_sq_le
  exact ((memL2N_of_memHsN hm).le_tsum p (fun q _ => sq_nonneg _)).trans (ne_normL2SqN_le_H2 hm)

/-- Almost-everywhere boundedness of the squared H¹₂ norm with the same radius
at every point of the closed interval, including its endpoints. -/
theorem boundedH12_iff_ae {Ψ : ℝ → Wf N D} {T B : ℝ} (hT : 0 < T) (hΨ : ContHsN 2 Ψ T) :
    (∀ t ∈ Icc 0 T, MemH12 (Ψ t) ∧ normH12Sq (Ψ t) ≤ B) ↔
    ∀ᵐ t ∂volume.restrict (Icc 0 T), MemH12 (Ψ t) ∧ normH12Sq (Ψ t) ≤ B := by
  constructor
  · intro h
    exact (ae_restrict_mem measurableSet_Icc).mono h
  intro h t ht
  let term (u : ℝ) (p : Fin N → Mom D) :=
    (1 + kSq (totalMom p) ^ 2) * (1 + kSqN p) * ‖Ψ u p‖ ^ 2
  have hn u p : 0 ≤ term u p := by dsimp [term]; positivity [kSqN_nonneg p]
  have hb (s : Finset (Fin N → Mom D)) : ∑ p ∈ s, term t p ≤ B := by
    let f := fun u => ∑ p ∈ s, term u p
    have hc : ContinuousOn f (Icc 0 T) := continuousOn_finsetSum _ fun p _ =>
      continuousOn_const.mul ((mode_continuous hΨ p).norm.pow 2)
    have he : (fun u => min (f u) B) =ᵐ[volume.restrict (Icc 0 T)] f := by
      filter_upwards [h] with u hu
      exact min_eq_left ((hu.1.sum_le_tsum s (fun p _ => hn u p)).trans hu.2)
    exact min_eq_left_iff.mp (Measure.eqOn_Icc_of_ae_eq volume hT.ne he (hc.inf continuousOn_const) hc ht)
  exact ⟨summable_of_sum_le (hn t) hb, Real.tsum_le_of_sum_le (hn t) hb⟩

private noncomputable def radiusWeight (p : Fin N → Mom D) : ℝ :=
  √((1 + kSq (totalMom p) ^ 2) * (1 + kSqN p))

private theorem radiusWeight_sq (p : Fin N → Mom D) :
    radiusWeight p ^ 2 = (1 + kSq (totalMom p) ^ 2) * (1 + kSqN p) :=
  Real.sq_sqrt (by positivity [kSqN_nonneg p])

private theorem weighted_mem_iff (f : Wf N D) :
    Memℓp (fun p => (radiusWeight p : ℂ) * f p) 2 ↔ MemH12 f := by
  rw [memℓp_gen_iff (by norm_num)]
  simp [MemH12, mul_pow, Real.norm_eq_abs, Complex.norm_real, sq_abs, radiusWeight_sq]

private noncomputable def weightedState (f : Wf N D) : ℓ²(Fin N → Mom D, ℂ) := by
  classical
  exact if h : MemH12 f then ⟨_, (weighted_mem_iff f).2 h⟩ else 0

private theorem weightedState_apply {f : Wf N D} (h : MemH12 f) (p : Fin N → Mom D) :
    weightedState f p = (radiusWeight p : ℂ) * f p := by simp [weightedState, h]

private theorem weightedState_norm {f : Wf N D} (h : MemH12 f) :
    ‖weightedState f‖ ^ 2 = normH12Sq f := by
  have hn := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (weightedState f)
  simpa [normH12Sq, weightedState_apply h, norm_mul, mul_pow, Real.norm_eq_abs,
    Complex.norm_real, sq_abs, radiusWeight_sq] using hn

/-- Characterization by a time-Bochner L∞ function valued in the weighted
Fourier Hilbert space. Its coordinates represent the same wavefunction a.e. -/
theorem boundedH12_iff_bochner {Ψ : ℝ → Wf N D} {T : ℝ} (hT : 0 < T) (hΨ : ContHsN 2 Ψ T) :
    (∃ B : ℝ, ∀ t ∈ Icc 0 T, MemH12 (Ψ t) ∧ normH12Sq (Ψ t) ≤ B) ↔
    ∃ U : Lp (ℓ²(Fin N → Mom D, ℂ)) ∞ (volume.restrict (Icc 0 T)),
      ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ p,
        U t p = (√((1 + kSq (totalMom p) ^ 2) * (1 + kSqN p)) : ℂ) * Ψ t p := by
  classical
  let μ := volume.restrict (Icc (0 : ℝ) T)
  constructor
  · rintro ⟨B, hb⟩
    have hm : AEStronglyMeasurable (fun t => weightedState (Ψ t)) μ := by
      apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset (Fin N → Mom D)))
        (f := fun s t => ∑ p ∈ s, lp.single 2 p ((radiusWeight p : ℂ) * Ψ t p))
      · intro s
        apply Finset.aestronglyMeasurable_fun_sum
        intro p _
        apply (lp.isometry_single (p := 2) p).continuous.comp_aestronglyMeasurable
        exact (continuousOn_const.mul (mode_continuous hΨ p)).aestronglyMeasurable measurableSet_Icc
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        simpa only [HasSum, SummationFilter.unconditional, weightedState_apply (hb t ht).1] using
          lp.hasSum_single (by norm_num) (weightedState (Ψ t))
    have hp : MemLp (fun t => weightedState (Ψ t)) ∞ μ := by
      apply memLp_top_of_bound hm (√B)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact Real.le_sqrt_of_sq_le ((weightedState_norm (hb t ht).1).le.trans (hb t ht).2)
    refine ⟨hp.toLp _, ?_⟩
    filter_upwards [hp.coeFn_toLp, ae_restrict_mem measurableSet_Icc] with t ht ht' p
    rw [ht]
    exact weightedState_apply (hb t ht').1 p
  · rintro ⟨U, hu⟩
    refine ⟨lpNorm U ∞ μ ^ 2, (boundedH12_iff_ae hT hΨ).2 ?_⟩
    filter_upwards [hu, ae_le_lpNorm_exponent_top (Lp.memLp U)] with t ht hb
    have he : ⇑(U t) = fun p => (radiusWeight p : ℂ) * Ψ t p := funext ht
    have hm : MemH12 (Ψ t) := (weighted_mem_iff _).1 (he ▸ (U t).property)
    have hx : weightedState (Ψ t) = U t := Subtype.ext (funext fun p =>
      (weightedState_apply hm p).trans (ht p).symm)
    exact ⟨hm, by rw [← weightedState_norm hm, hx]; exact pow_le_pow_left₀ (norm_nonneg _) hb 2⟩

variable [NeZero N] {Vee : Fn D} {fermionic : Bool} {Ψ₀ : Wf N D}
  {ρ ρ' ρ'' : ℝ → Fn D} {T c : ℝ}

omit [NeZero N] in
private theorem inClass_of_essential {Ψ : ℝ → Wf N D} {V : ℝ → Fn D} {τ : ℝ}
    (hτ : 0 < τ) (hsol : IsSolution Vee V Ψ₀ τ Ψ)
    (hb : ∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Icc 0 τ), MemH12 (Ψ t) ∧ normH12Sq (Ψ t) ≤ B) :
    InClass Ψ τ := by
  obtain ⟨B, hB⟩ := hb
  obtain ⟨Ψ', hd, hc, _⟩ := hsol.2.2
  exact ⟨hsol.1, ⟨B, (boundedH12_iff_ae hτ hsol.1).2 hB⟩, Ψ', hd, hc⟩

/-- Lemma 3.10 for the essential state class on the positive time interval. -/
theorem paper_lemma_3_10_essential_state (hD : D ≤ 3) (hVee : VeeAssumption Vee)
    (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) {T' : ℝ} (hT' : T' ∈ Ioc 0 T)
    {Ψ : ℝ → Wf N D} {V : ℝ → Fn D} (hΨ : ∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Icc 0 T'),
      MemH12 (Ψ t) ∧ normH12Sq (Ψ t) ≤ B)
    (hV : ∀ t ∈ Icc 0 T', IsVPsi Vee ρ ρ'' t (Ψ t) (V t))
    (hsol : IsSolution Vee (nlsPot V ρ' Ψ) Ψ₀ T' Ψ) :
    (∀ t ∈ Icc 0 T', density (Ψ t) = ρ t) ∧ (∀ t ∈ Icc 0 T', nlsPot V ρ' Ψ t = V t) ∧
      IsSolution Vee V Ψ₀ T' Ψ :=
  paper_lemma_3_10_lions_magenes hD hVee hdata hT' (inClass_of_essential hT'.1 hsol hΨ) hV hsol

/-- Lemma 3.11 for two solutions essentially bounded in H¹₂. -/
theorem paper_lemma_3_11_essential_state (hD : D ≤ 3) (hVee : VeeAssumption Vee)
    (hdata : DensityData N fermionic Ψ₀ ρ ρ' ρ'' T c) {T' : ℝ} (hT' : T' ∈ Ioc 0 T)
    {Ψ Φ : ℝ → Wf N D} {V W : ℝ → Fn D} (hΨ : ∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Icc 0 T'),
      MemH12 (Ψ t) ∧ normH12Sq (Ψ t) ≤ B)
    (hV : ∀ t ∈ Icc 0 T', IsVPsi Vee ρ ρ'' t (Ψ t) (V t))
    (hsol : IsSolution Vee (nlsPot V ρ' Ψ) Ψ₀ T' Ψ) (hΦ : ∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Icc 0 T'),
      MemH12 (Φ t) ∧ normH12Sq (Φ t) ≤ B)
    (hW : ∀ t ∈ Icc 0 T', IsVPsi Vee ρ ρ'' t (Φ t) (W t))
    (hsolΦ : IsSolution Vee (nlsPot W ρ' Φ) Ψ₀ T' Φ) :
    ∀ t ∈ Icc 0 T', Ψ t = Φ t :=
  paper_lemma_3_11 hD hVee hdata hT' (inClass_of_essential hT'.1 hsol hΨ) hV hsol
    (inClass_of_essential hT'.1 hsolΦ hΦ) hW hsolΦ

end DFT.Continuum.Torus.TimeDependent.Density
