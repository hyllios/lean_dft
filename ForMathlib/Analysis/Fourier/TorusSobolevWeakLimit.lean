/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import ForMathlib.Analysis.Fourier.TorusSobolev
import ForMathlib.Analysis.InnerProductSpace.WeakHilbertLimit
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Weak limits in the time-integrated Sobolev space of the torus

## Main results

* `spectral_potential_weak_subsequence` extracts a subsequence in Bochner L² of the weighted
  Fourier Hilbert space. Testing on measurable time sets and single spatial modes identifies
  the weak limit, with the original squared norm bound. (statement pending approval)
-/

namespace DFT.Continuum.Torus.TDDFT

open Filter Set Topology MeasureTheory
open scoped lp ComplexConjugate

variable {D : ℕ}

/-- Convergence in the squared L² norm implies convergence of each Fourier coefficient. -/
theorem tendsto_coeff_of_tendsto_normL2Sq {α : Type*} {l : Filter α} {f : α → Fn D} {g : Fn D}
    (hm : ∀ᶠ i in l, MemL2 (f i - g))
    (hc : Tendsto (fun i => normL2Sq (f i - g)) l (𝓝 0)) (q : Mom D) :
    Tendsto (fun i => f i q) l (𝓝 (g q)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h := hc.sqrt
  rw [Real.sqrt_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [hm] with i hi
  exact Real.le_sqrt_of_sq_le (hi.le_tsum q fun _ _ => sq_nonneg _)

private theorem space_separable : TopologicalSpace.SeparableSpace (ℓ²(Mom D, ℂ)) := by
  let b : HilbertBasis (Mom D) ℂ (ℓ²(Mom D, ℂ)) := ⟨LinearIsometryEquiv.refl ℂ _⟩
  apply TopologicalSpace.isSeparable_univ_iff.mp
  have h := ((Set.countable_range b).isSeparable.span (R := ℂ)).closure
  change TopologicalSpace.IsSeparable
    (↑(Submodule.span ℂ (Set.range b)).topologicalClosure : Set (ℓ²(Mom D, ℂ))) at h
  simpa only [b.dense_span, Submodule.top_coe] using h

private noncomputable def weight (q : Mom D) : ℝ := √(1 + kSq q ^ 2)

private theorem weight_sq (q : Mom D) : weight q ^ 2 = 1 + kSq q ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem weighted_mem {f : Fn D} (h : MemHs 2 f) :
    Memℓp (fun q => (weight q : ℂ) * f q) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simpa [MemHs, norm_mul, mul_pow, Real.norm_eq_abs, weight_sq, Complex.norm_real, sq_abs] using h

private noncomputable def weighted (f : Fn D) : ℓ²(Mom D, ℂ) := by
  classical
  exact if h : MemHs 2 f then ⟨_, weighted_mem h⟩ else 0

private theorem weighted_apply {f : Fn D} (h : MemHs 2 f) (q : Mom D) :
    weighted f q = (weight q : ℂ) * f q := by simp [weighted, h]

private theorem weighted_norm {f : Fn D} (h : MemHs 2 f) :
    ‖weighted f‖ ^ 2 = normHsSq 2 f := by
  have hn := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (weighted f)
  simpa [normHsSq, weighted_apply h, norm_mul, mul_pow, Real.norm_eq_abs, Complex.norm_real,
    weight_sq, sq_abs] using hn

private theorem norm_sq_toLp {α H : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {f : α → H} (h : MemLp f 2 μ) :
    ‖h.toLp f‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 ∂μ := by
  let v := h.toLp f
  calc
    ‖v‖ ^ 2 = (inner ℂ v v).re := (inner_self_eq_norm_sq (𝕜 := ℂ) v).symm
    _ = ∫ t, (inner ℂ (v t) (v t)).re ∂μ := by
      exact (integral_re (L2.integrable_inner (𝕜 := ℂ) v v)).symm
    _ = _ := integral_congr_ae ((h.coeFn_toLp).mono fun t ht => by
      change (inner ℂ (h.toLp f t) (h.toLp f t)).re = _
      rw [ht]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) _)

private theorem weighted_lift {τ : ℝ} (hτ : 0 ≤ τ) {A : ℝ → Fn D}
    (hm : ∀ t ∈ Icc 0 τ, MemHs 2 (A t))
    (ha : ∀ q, ContinuousOn (fun t => A t q) (Icc 0 τ))
    (hi : IntervalIntegrable (fun t => normHsSq 2 (A t)) volume 0 τ) :
    let μ := volume.restrict (Icc (0 : ℝ) τ)
    ∃ u : Lp (ℓ²(Mom D, ℂ)) 2 μ,
      (∀ᵐ t ∂μ, ∀ q, (u t) q = (weight q : ℂ) * A t q) ∧
        ‖u‖ ^ 2 = ∫ t in (0 : ℝ)..τ, normHsSq 2 (A t) := by
  classical
  let μ := volume.restrict (Icc (0 : ℝ) τ)
  have hmeas : AEStronglyMeasurable (fun t => weighted (A t)) μ := by
    apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset (Mom D)))
      (f := fun s t => ∑ q ∈ s, lp.single 2 q ((weight q : ℂ) * A t q))
    · intro s
      apply Finset.aestronglyMeasurable_fun_sum
      intro q _
      apply (lp.isometry_single (p := 2) q).continuous.comp_aestronglyMeasurable
      exact (continuousOn_const.mul (ha q)).aestronglyMeasurable measurableSet_Icc
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      simpa only [HasSum, SummationFilter.unconditional, weighted_apply (hm t ht)] using
        lp.hasSum_single (by norm_num) (weighted (A t))
  have heq : (fun t => ‖weighted (A t)‖ ^ 2) =ᵐ[μ] fun t => normHsSq 2 (A t) :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => weighted_norm (hm t ht)
  have hp := (memLp_two_iff_integrable_sq_norm hmeas).2
    (((intervalIntegrable_iff_integrableOn_Icc_of_le hτ).1 hi).congr heq.symm)
  refine ⟨hp.toLp _, ?_, ?_⟩
  · filter_upwards [hp.coeFn_toLp, ae_restrict_mem measurableSet_Icc] with t ht ht' q
    rw [ht, weighted_apply (hm t ht')]
  · rw [norm_sq_toLp hp, integral_congr_ae heq, intervalIntegral.integral_of_le hτ]
    exact integral_Icc_eq_integral_Ioc

private theorem identify_mode {μ : Measure ℝ} [IsFiniteMeasure μ]
    (u : ℕ → Lp (ℓ²(Mom D, ℂ)) 2 μ) (v : Lp (ℓ²(Mom D, ℂ)) 2 μ)
    (hw : ∀ z, Tendsto (fun n => inner ℂ (u n) z) atTop (𝓝 (inner ℂ v z))) (q : Mom D)
    {a : ℕ → ℝ → ℂ} {w : ℝ → ℂ}
    (hr : ∀ n, (fun t => u n t q) =ᵐ[μ] a n)
    (ha : ∀ n, AEStronglyMeasurable (a n) μ)
    (hc : ∀ᵐ t ∂μ, Tendsto (fun n => a n t) atTop (𝓝 (w t)))
    {C : ℝ} (hb : ∀ n, ∀ᵐ t ∂μ, ‖a n t‖ ≤ C) :
    (fun t => v t q) =ᵐ[μ] w := by
  classical
  let ev := lp.evalCLM ℂ (fun _ : Mom D => ℂ) 2 q
  have hv : Integrable (fun t => v t q) μ :=
    ev.integrable_comp (MemLp.integrable (by norm_num) (Lp.memLp v))
  have hwb : ∀ᵐ t ∂μ, ‖w t‖ ≤ C := by
    filter_upwards [hc, ae_all_iff.2 hb] with t ht ht'
    exact le_of_tendsto' ht.norm ht'
  have hwi := (integrable_const C (μ := μ)).mono'
    (aestronglyMeasurable_of_tendsto_ae atTop ha hc) hwb
  apply hv.ae_eq_of_forall_setIntegral_eq _ _ hwi
  intro s hs hsμ
  let e : ℓ²(Mom D, ℂ) := lp.single 2 q 1
  let z : Lp (ℓ²(Mom D, ℂ)) 2 μ := indicatorConstLp 2 hs hsμ.ne e
  have he (g : Lp (ℓ²(Mom D, ℂ)) 2 μ) :
      inner ℂ z g = ∫ t in s, g t q ∂μ := by
    rw [L2.inner_indicatorConstLp_eq_setIntegral_inner ℂ g hs e hsμ.ne]
    simp [e, lp.inner_single_left, RCLike.inner_apply]
  have hweak := (Complex.continuous_conj.tendsto _).comp (hw z)
  simp only [Function.comp_def, inner_conj_symm] at hweak
  simp only [he] at hweak
  have hactual : Tendsto (fun n => ∫ t in s, a n t ∂μ) atTop (𝓝 (∫ t in s, w t ∂μ)) :=
    tendsto_integral_filter_of_norm_le_const (Eventually.of_forall fun n => (ha n).restrict)
      ⟨C, Eventually.of_forall fun n => ae_restrict_of_ae (hb n)⟩ (ae_restrict_of_ae hc)
  have hrep n : (∫ t in s, u n t q ∂μ) = ∫ t in s, a n t ∂μ :=
    integral_congr_ae (ae_restrict_of_ae (hr n))
  exact tendsto_nhds_unique (hweak.congr hrep) hactual

/-- Extract a weakly convergent subsequence in Bochner L² of the H² Fourier coordinates,
and identify every Fourier coefficient of its limit simultaneously almost everywhere. -/
theorem spectral_potential_weak_subsequence {D : ℕ} {τ B : ℝ} (hτ : 0 ≤ τ)
    {A : ℕ → ℝ → Fn D} {W : ℝ → Fn D}
    (hm : ∀ n t, t ∈ Icc 0 τ → MemHs 2 (A n t))
    (ha : ∀ n q, ContinuousOn (fun t => A n t q) (Icc 0 τ))
    (hc : ∀ t ∈ Icc 0 τ, ∀ q, Tendsto (fun n => A n t q) atTop (𝓝 (W t q)))
    (hu : ∀ q, ∃ C, ∀ n, ∀ t ∈ Icc 0 τ, ‖A n t q‖ ≤ C)
    (hi : ∀ n, IntervalIntegrable (fun t => normHsSq 2 (A n t)) volume 0 τ)
    (hb : ∀ n, (∫ t in (0 : ℝ)..τ, normHsSq 2 (A n t)) ≤ B) :
    let μ := volume.restrict (Icc (0 : ℝ) τ)
    ∃ (u : ℕ → Lp (ℓ²(Mom D, ℂ)) 2 μ) (φ : ℕ → ℕ) (v : Lp (ℓ²(Mom D, ℂ)) 2 μ),
      StrictMono φ ∧
      (∀ n, ∀ᵐ t ∂μ, ∀ q, (u n t) q = (√(1 + kSq q ^ 2) : ℂ) * A n t q) ∧
      (∀ z, Tendsto (fun n => inner ℂ (u (φ n)) z) atTop (𝓝 (inner ℂ v z))) ∧
      (∀ᵐ t ∂μ, ∀ q, v t q = (√(1 + kSq q ^ 2) : ℂ) * W t q) ∧
      ‖v‖ ^ 2 ≤ B
  := by
  let μ := volume.restrict (Icc (0 : ℝ) τ)
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let : TopologicalSpace.SeparableSpace (ℓ²(Mom D, ℂ)) := space_separable
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (volume.restrict (Icc 0 τ)))
  choose u hur hun using fun n => weighted_lift hτ (hm n) (ha n) (hi n)
  obtain ⟨φ, v, hφ, hw, hv⟩ := InnerProductSpace.exists_subseq_inner_tendsto_of_norm_le u
    (fun n => Real.le_sqrt_of_sq_le ((hun n).le.trans (hb n)))
  refine ⟨u, φ, v, hφ, hur, hw, ae_all_iff.2 fun q => ?_, ?_⟩
  · obtain ⟨C, hC⟩ := hu q
    apply identify_mode (fun n => u (φ n)) v hw q (a := fun n t => (weight q : ℂ) * A (φ n) t q)
    · exact fun n => (hur (φ n)).mono fun t ht => ht q
    · exact fun n => (continuousOn_const.mul (ha (φ n) q)).aestronglyMeasurable measurableSet_Icc
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact ((hc t ht q).comp hφ.tendsto_atTop).const_mul _
    · refine fun n => (ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC (φ n) t ht) (norm_nonneg _)
  · have hB : 0 ≤ B := (sq_nonneg _).trans ((hun 0).le.trans (hb 0))
    exact (pow_le_pow_left₀ (norm_nonneg v) hv 2).trans (Real.sq_sqrt hB).le

/-- In the coefficient convention of the paper, the norm of the identified weak limit
bounds its time-integrated H² energy, including almost-everywhere summability. -/
theorem weak_potential_H2_bound {D : ℕ} {τ B : ℝ} (hτ : 0 ≤ τ) {W : ℝ → Fn D}
    (v : Lp (ℓ²(Mom D, ℂ)) 2 (volume.restrict (Icc (0 : ℝ) τ)))
    (h : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) τ), ∀ q,
      v t q = (√(1 + kSq q ^ 2) : ℂ) * W t q) (hb : ‖v‖ ^ 2 ≤ B) :
    (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) τ), MemHs 2 (W t)) ∧
      IntervalIntegrable (fun t => normHsSq 2 (W t)) volume 0 τ ∧
      (∫ t in (0 : ℝ)..τ, normHsSq 2 (W t)) ≤ B
  := by
  let μ := volume.restrict (Icc (0 : ℝ) τ)
  have hpoint : ∀ᵐ t ∂μ, MemHs 2 (W t) ∧ ‖v t‖ ^ 2 = normHsSq 2 (W t) := by
    filter_upwards [h] with t ht
    have hterm (q : Mom D) : ‖v t q‖ ^ 2 = (1 + kSq q ^ 2) * ‖W t q‖ ^ 2 := by
      rw [ht q, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (by positivity)]
    have hsum := (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).1 (v t).property
    have hn := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (v t)
    exact ⟨by simpa [MemHs, hterm] using hsum, by simpa [normHsSq, hterm] using hn⟩
  have heq := hpoint.mono fun _ ht => ht.2
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).1 (Lp.memLp v)
  refine ⟨hpoint.mono fun _ ht => ht.1,
    (intervalIntegrable_iff_integrableOn_Icc_of_le hτ).2 (hi.congr heq), ?_⟩
  have hn := norm_sq_toLp (Lp.memLp v)
  rw [intervalIntegral.integral_of_le hτ, ← integral_Icc_eq_integral_Ioc]
  change (∫ t, normHsSq 2 (W t) ∂μ) ≤ B
  rw [← integral_congr_ae heq]
  rw [Lp.toLp_coeFn] at hn
  exact hn.ge.trans hb

end DFT.Continuum.Torus.TDDFT
