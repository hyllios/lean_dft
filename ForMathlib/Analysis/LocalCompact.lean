/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.MeasureTheory.Young
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Convolution with an integrable kernel, then localisation, is compact

Let `K ∈ L¹(E)` and let `f_n` be bounded in `L²` and weakly null. Then `1_B (K ⋆ f_n) → 0` in `L²`
for every measurable `B` of finite measure. This is the local compactness behind the HVZ theorem
(H4 of `docs/proposals/hvz-ground-state-2026-12.md`, weakly-null form).

The proof approximates `K` in `L¹` by a continuous compactly supported `K'`. Young's inequality
bounds `(K - K') ⋆ f_n` uniformly in `L²`. For `K' ∈ L²`,
`(K' ⋆ f_n)(x) = ⟪conj K'(x - ·), f_n⟫ → 0` pointwise, with a uniform bound, so dominated
convergence on `B` finishes.

## Main results

* `ForMathlib.tendsto_eLpNorm_indicator_convolution`.
-/

namespace ForMathlib

open MeasureTheory Filter Topology ENNReal
open scoped Convolution ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "mulC" => ContinuousLinearMap.mul ℂ ℂ

lemma convolution_mulC_eq (K f : E → ℂ) (x : E) :
    (K ⋆[mulC] f) x = ∫ y, K (x - y) * f y := by
  rw [convolution_eq_swap]; rfl

/-- **Pointwise splitting bound.** If `K'(x - ·) f` is integrable, then
`‖(K ⋆ f)(x) - (K' ⋆ f)(x)‖ ≤ ∫ |f(y)| |(K - K')(x - y)| dy`, also when `K(x - ·) f` is not
integrable (then the right side is `∞`). -/
lemma enorm_convolution_sub_le {K K' f : E → ℂ} (hK : AEStronglyMeasurable K)
    (hK' : AEStronglyMeasurable K') (hf : AEStronglyMeasurable f) {x : E}
    (hx : Integrable fun y => K' (x - y) * f y) :
    ‖(K ⋆[mulC] f) x - (K' ⋆[mulC] f) x‖ₑ ≤ ∫⁻ y, ‖f y‖ₑ * ‖(K - K') (x - y)‖ₑ := by
  have hm : AEStronglyMeasurable (fun y => (K - K') (x - y) * f y) :=
    (hK.sub hK').convolution_integrand_swap_snd mulC hf x
  have heq : ∀ y, ‖f y‖ₑ * ‖(K - K') (x - y)‖ₑ = ‖(K - K') (x - y) * f y‖ₑ := fun y => by
    rw [eNorm_mul, mul_comm]
  by_cases hKx : Integrable fun y => K (x - y) * f y
  · rw [convolution_mulC_eq, convolution_mulC_eq, ← integral_sub hKx hx]
    simp_rw [heq]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
    congr 1; funext y; simp [sub_mul]
  · have htop : ∫⁻ y, ‖(K - K') (x - y) * f y‖ₑ = ⊤ := by
      by_contra hne
      refine hKx ((Integrable.add ⟨hm, lt_top_iff_ne_top.mpr hne⟩ hx).congr
        (Eventually.of_forall fun y => ?_))
      simp [sub_mul]
    simp_rw [heq, htop]
    exact le_top

variable {K : E → ℂ} {f : ℕ → E → ℂ}

/-- For `K' ∈ L²`, weak nullity of `f_n` makes `(K' ⋆ f_n)(x) → 0` at every `x`. -/
lemma tendsto_convolution_apply_of_weak {K' : E → ℂ} (hK' : MemLp K' 2)
    (hweak : ∀ g : E → ℂ, MemLp g 2 → Tendsto (fun n => ∫ y, conj (g y) * f n y) atTop (𝓝 0))
    (x : E) : Tendsto (fun n => (K' ⋆[mulC] f n) x) atTop (𝓝 0) := by
  have hg : MemLp (fun y => conj (K' (x - y))) 2 :=
    (hK'.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)).star
  refine (hweak _ hg).congr fun n => ?_
  rw [convolution_mulC_eq]
  simp

lemma eNorm_convolution_le_two {K' f : E → ℂ} (hK' : MemLp K' 2) (hf : MemLp f 2) (x : E) :
    ‖(K' ⋆[mulC] f) x‖ₑ ≤ eLpNorm K' 2 * eLpNorm f 2 := by
  have h := eNorm_convolution_le (p := 2) (q := 2) mulC hK'.aestronglyMeasurable
    hf.aestronglyMeasurable x
  have hL : ‖mulC‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.mpr (ContinuousLinearMap.opNorm_mul_le ℂ ℂ)
  refine h.trans ?_
  rw [mul_assoc]
  exact (mul_le_mul' hL le_rfl).trans (one_mul _).le

/-- The difference term: `‖1_B (K ⋆ f) - 1_B (K' ⋆ f)‖₂ ≤ ‖f‖₂ ‖K - K'‖₁` when `K' ∈ L²`. -/
lemma eLpNorm_indicator_convolution_sub_le {K' f : E → ℂ} (hK : Integrable K)
    (hK' : MemLp K' 2) (hf : MemLp f 2) {B : Set E} (hB : MeasurableSet B) :
    eLpNorm (B.indicator (K ⋆[mulC] f) - B.indicator (K' ⋆[mulC] f)) 2 ≤
      eLpNorm f 2 * eLpNorm (K - K') 1 := by
  have hKm := hK.aestronglyMeasurable
  have hK'm := hK'.aestronglyMeasurable
  have hfm := hf.aestronglyMeasurable
  have hY := eLpNorm_le_young_of_le (μ := volume) (C := 1)
    (h := (K ⋆[mulC] f) - (K' ⋆[mulC] f)) (f := f) (g := K - K')
    ((hKm.convolution mulC hfm).sub (hK'm.convolution mulC hfm)) hfm (hKm.sub hK'm)
    (Eventually.of_forall fun x => by
      rw [one_mul, Pi.sub_apply]
      refine enorm_convolution_sub_le hKm hK'm hfm ?_
      have h1 : MemLp (fun y => K' (x - y)) 2 :=
        hK'.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
      exact h1.integrable_mul hf)
    (p := 2) (q := 1) (r := 2) one_le_two le_rfl two_pos (by norm_num)
  simp only [ENNReal.ofReal_ofNat, ENNReal.ofReal_one, one_mul] at hY
  have h1 := eLpNorm_indicator_le (μ := volume) (p := 2)
    ((K ⋆[mulC] f) - (K' ⋆[mulC] f)) hB.nullMeasurableSet
  have hsub : B.indicator (K ⋆[mulC] f) - B.indicator (K' ⋆[mulC] f) =
      B.indicator ((K ⋆[mulC] f) - (K' ⋆[mulC] f)) := by
    ext x; by_cases hx : x ∈ B <;> simp [hx]
  rw [hsub]
  exact h1.trans hY

/-- The main term: for continuous compactly supported `K'`, `‖1_B (K' ⋆ f_n)‖₂ → 0`. -/
lemma tendsto_eLpNorm_indicator_convolution_of_continuous {K' : E → ℂ}
    (hK'c : HasCompactSupport K') (hK'cont : Continuous K')
    (hf : ∀ n, MemLp (f n) 2) {M : ℝ≥0∞} (hM : M ≠ ⊤) (hfM : ∀ n, eLpNorm (f n) 2 ≤ M)
    (hweak : ∀ g : E → ℂ, MemLp g 2 → Tendsto (fun n => ∫ y, conj (g y) * f n y) atTop (𝓝 0))
    {B : Set E} (hB : MeasurableSet B) (hBf : volume B ≠ ⊤) :
    Tendsto (fun n => eLpNorm (B.indicator (K' ⋆[mulC] f n)) 2) atTop (𝓝 0) := by
  have hK'2 : MemLp K' 2 := hK'cont.memLp_of_hasCompactSupport hK'c
  have hli : ∀ n, LocallyIntegrable (f n) volume := fun n =>
    (hf n).locallyIntegrable (p := 2) (by norm_num)
  have hcont : ∀ n, Continuous (K' ⋆[mulC] f n) := fun n =>
    HasCompactSupport.continuous_convolution_left mulC hK'c hK'cont (hli n)
  set C := eLpNorm K' 2 * M
  have hbd : ∀ n x, ‖(K' ⋆[mulC] f n) x‖ₑ ≤ C := fun n x =>
    (eNorm_convolution_le_two hK'2 (hf n) x).trans (mul_le_mul' le_rfl (hfM n))
  have hC : C ≠ ⊤ := mul_ne_top hK'2.eLpNorm_ne_top hM
  have hlim : Tendsto (fun n => ∫⁻ x, ‖B.indicator (K' ⋆[mulC] f n) x‖ₑ ^ (2 : ℝ)) atTop
      (𝓝 0) := by
    have h0 : (∫⁻ _ : E, (0 : ℝ≥0∞)) = 0 := lintegral_zero
    rw [← h0]
    refine tendsto_lintegral_of_dominated_convergence (B.indicator fun _ => C ^ (2 : ℝ))
      (fun n => ((hcont n).measurable.indicator hB).eNorm.pow_const _)
      (fun n => Eventually.of_forall fun x => ?_) ?_ (Eventually.of_forall fun x => ?_)
    · by_cases hx : x ∈ B
      · simp only [Set.indicator_of_mem hx]
        exact ENNReal.rpow_le_rpow (hbd n x) (by norm_num)
      · simp [Set.indicator_of_notMem hx]
    · rw [lintegral_indicator hB, setLIntegral_const]
      exact mul_ne_top (rpow_ne_top_of_nonneg (by norm_num) hC) hBf
    · by_cases hx : x ∈ B
      · simp only [Set.indicator_of_mem hx]
        have h1 := (tendsto_convolution_apply_of_weak hK'2 hweak x).eNorm
        rw [eNorm_zero] at h1
        have h2 := ((ENNReal.continuous_rpow_const (y := 2)).tendsto 0).comp h1
        rw [ENNReal.zero_rpow_of_pos two_pos] at h2
        exact h2
      · simp [Set.indicator_of_notMem hx]
  have h2 := ((ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0).comp hlim
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h2
  refine h2.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ofNat_ne_top
    ((hcont n).measurable.indicator hB).aestronglyMeasurable]
  simp

/-- **Localised convolutions of weakly null sequences tend to zero** (H4, abstract form). Let `K`
be integrable and `f_n` bounded in `L²` and weakly null. Then `‖1_B (K ⋆ f_n)‖₂ → 0` for every
measurable `B` of finite measure. -/
theorem tendsto_eLpNorm_indicator_convolution (hK : Integrable K)
    (hf : ∀ n, MemLp (f n) 2) {M : ℝ≥0∞} (hM : M ≠ ⊤) (hfM : ∀ n, eLpNorm (f n) 2 ≤ M)
    (hweak : ∀ g : E → ℂ, MemLp g 2 → Tendsto (fun n => ∫ y, conj (g y) * f n y) atTop (𝓝 0))
    {B : Set E} (hB : MeasurableSet B) (hBf : volume B ≠ ⊤) :
    Tendsto (fun n => eLpNorm (B.indicator (K ⋆[mulC] f n)) 2) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε.ne').ne'
  have hM1 : M + 1 ≠ ⊤ := add_ne_top.mpr ⟨hM, one_ne_top⟩
  have hM10 : M + 1 ≠ 0 := by simp
  have hδ : ε / 2 / (M + 1) ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hε2, hM1⟩
  obtain ⟨K', hK'c, hKK', hK'cont, -⟩ :=
    (memLp_one_iff_integrable.mpr hK).exists_hasCompactSupport_eLpNorm_sub_le one_ne_top hδ
  have hK'2 : MemLp K' 2 := hK'cont.memLp_of_hasCompactSupport hK'c
  have hdiff : ∀ n, eLpNorm (B.indicator (K ⋆[mulC] f n) - B.indicator (K' ⋆[mulC] f n)) 2 ≤
      ε / 2 := fun n => by
    have hfM1 : eLpNorm (f n) 2 ≤ M + 1 := (hfM n).trans (le_add_right (le_refl M))
    have h2 : eLpNorm (f n) 2 * eLpNorm (K - K') 1 ≤ (M + 1) * (ε / 2 / (M + 1)) :=
      mul_le_mul' hfM1 hKK'
    rw [← ENNReal.mul_div_cancel hM10 hM1 (b := ε / 2)]
    exact (eLpNorm_indicator_convolution_sub_le hK hK'2 (hf n) hB).trans h2
  have hmain := tendsto_eLpNorm_indicator_convolution_of_continuous hK'c hK'cont hf hM hfM
    hweak hB hBf
  filter_upwards [(ENNReal.tendsto_nhds_zero.mp hmain) (ε / 2)
    (ENNReal.half_pos hε.ne')] with n hn
  set u := B.indicator (K ⋆[mulC] f n)
  set v := B.indicator (K' ⋆[mulC] f n)
  have htri : eLpNorm (u - v + v) 2 ≤ eLpNorm (u - v) 2 + eLpNorm v 2 := eLpNorm_add_le one_le_two
  rw [sub_add_cancel] at htri
  exact htri.trans ((add_le_add (hdiff n) hn).trans (ENNReal.add_halves ε).le)

end ForMathlib
