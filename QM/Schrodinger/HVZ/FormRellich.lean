/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Schrodinger.HVZ.FermionicFormBound
import QM.Schrodinger.HVZ.Local
import ForMathlib.Analysis.InnerProductSpace.BottomSpectrum

/-!
# Local compactness of molecular form-domain states

## Main results

Bounded kinetic energy and bounded L² norm give a subsequence converging locally
in L² to an H¹ vector. The proof cuts off the Fourier transform at finite radius.
-/

noncomputable section

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem SpaceDHilbertSpace
open QM.Schrodinger.Kato MeasureTheory SchwartzMap Filter Topology Constants
open scoped FourierTransform ENNReal

namespace QM.Schrodinger.HVZ

variable {d : ℕ}

/-- Multiplication of an L² wavefunction by an essentially bounded symbol. -/
def boundedMultiplier {m : Space d → ℂ} (hm : MemLp m ⊤ volume) :
    SpaceDHilbertSpace d →L[ℂ] SpaceDHilbertSpace d :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ⊤ 2 2 (hm.toLp m)

lemma boundedMultiplier_ae {m : Space d → ℂ} (hm : MemLp m ⊤ volume) (u : SpaceDHilbertSpace d) :
    ⇑(boundedMultiplier hm u) =ᵐ[volume] fun x => m x * u x := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (hm.toLp m) u,
    hm.coeFn_toLp] with x hx he
  exact hx.trans (by simp [he])

private lemma ind_mem {s : Set (Space d)} (hs : MeasurableSet s) :
    MemLp (s.indicator (fun _ => (1 : ℂ))) ⊤ volume :=
  (memLp_top_const 1).indicator hs.nullMeasurableSet

/-- Cut an L² vector down to a measurable region. -/
def regionCut {s : Set (Space d)} (hs : MeasurableSet s) :
    SpaceDHilbertSpace d →L[ℂ] SpaceDHilbertSpace d := boundedMultiplier (ind_mem hs)

lemma regionCut_ae {s : Set (Space d)} (hs : MeasurableSet s) (u : SpaceDHilbertSpace d) :
    ⇑(regionCut hs u) =ᵐ[volume] s.indicator ⇑u := by
  filter_upwards [boundedMultiplier_ae (ind_mem hs) u] with x hx
  exact hx.trans (by by_cases h : x ∈ s <;> simp [h])

lemma norm_regionCut_le {s : Set (Space d)} (hs : MeasurableSet s) (u : SpaceDHilbertSpace d) :
    ‖regionCut hs u‖ ≤ ‖u‖ := by
  refine (Lp.norm_le_mul_norm_of_ae_le_mul (c := 1) ?_).trans_eq (one_mul _)
  filter_upwards [regionCut_ae hs u] with x hx
  rw [hx, one_mul]
  by_cases h : x ∈ s <;> simp [h]

lemma norm_regionCut_sq {s : Set (Space d)} (hs : MeasurableSet s) (u : SpaceDHilbertSpace d) :
    ‖regionCut hs u‖ ^ 2 = ∫ x in s, ‖u x‖ ^ 2 := by
  rw [norm_sq_eq_integral, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [regionCut_ae hs u] with x hx
  rw [hx]; by_cases h : x ∈ s <;> simp [h]

private def smoothL (d : ℕ) : SpaceDHilbertSpace d →L[ℂ] SpaceDHilbertSpace d :=
  (fourierUnitary d).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L boundedMultiplier mem_besselInv

private lemma smoothL_schwartz (g : 𝓢(Space d, ℂ)) :
    smoothL d (schwartzIncl volume g) = schwartzIncl volume (formSmooth g) := by
  apply (fourierUnitary d).injective
  change fourierUnitary d ((fourierUnitary d).symm _) = _
  rw [LinearIsometryEquiv.apply_symm_apply, fourierUnitary_apply, schwartzIncl_fourier_eq,
    formSmooth_apply, FourierInvPair.fourier_fourierInv_eq]
  apply Lp.ext
  filter_upwards [boundedMultiplier_ae mem_besselInv (schwartzIncl volume g), schwartzIncl_coe_ae g,
    schwartzIncl_coe_ae (smulLeftCLM ℂ besselInv g)] with ξ h₁ h₂ h₃
  exact h₁.trans (by rw [h₂, h₃, smulLeftCLM_apply_apply besselInv_temperate, smul_eq_mul])

private lemma smoothL_injective : Function.Injective (smoothL d) := by
  intro a b h
  have he : boundedMultiplier mem_besselInv a = boundedMultiplier mem_besselInv b :=
    (fourierUnitary d).symm.injective h
  apply Lp.ext
  filter_upwards [SpaceDHilbertSpace.ext_iff.mp he, boundedMultiplier_ae mem_besselInv a,
    boundedMultiplier_ae mem_besselInv b] with ξ h₀ h₁ h₂
  rw [h₁, h₂] at h₀
  exact mul_left_cancel₀ (norm_ne_zero_iff.mp (by rw [besselInv_norm]; positivity)) h₀

private lemma smoothL_mem (b : SpaceDHilbertSpace d) :
    smoothL d b ∈ SobolevSubmodule d 1 := by
  rw [mem_sobolevSubmodule_iff, TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier,
    Lp.fourier_toTemperedDistribution_eq]
  refine ⟨b, ?_⟩
  have he : 𝓕 (smoothL d b) = (mem_besselInv (d := d)).toLp _ • b := by
    change fourierUnitary d ((fourierUnitary d).symm _) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    apply Lp.ext
    filter_upwards [boundedMultiplier_ae mem_besselInv b,
      Lp.coeFn_lpSMul (r := 2) (mem_besselInv.toLp _) b,
      (mem_besselInv (d := d)).coeFn_toLp] with x hx hy hz
    exact hx.trans (by rw [hy, Pi.smul_apply', hz, smul_eq_mul])
  rw [he, Lp.toTemperedDistribution_smul_eq besselInv_temperate,
    TemperedDistribution.smulLeftCLM_smulLeftCLM_apply besselInv_temperate (by fun_prop)]
  have cancel : besselInv * (fun ξ : Space d => (((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) =
      fun _ => 1 := by
    funext ξ
    simp only [Pi.mul_apply, besselInv, ← Complex.ofReal_mul,
      ← Real.rpow_add (by positivity : 0 < 1 + ‖ξ‖ ^ 2)]
    norm_num
  rw [cancel, TemperedDistribution.smulLeftCLM_const, one_smul]

private lemma smooth_identity (g : 𝓢(Space d, ℂ)) :
    ‖schwartzIncl volume g‖ ^ 2 = ‖schwartzIncl volume (formSmooth g)‖ ^ 2 +
      ((2 * Real.pi) ^ 2)⁻¹ * (2 * kinForm (formSmooth g)) := by
  let f := formSmooth g
  have hf : 𝓕 f = smulLeftCLM ℂ besselInv g := by
    rw [show f = _ from formSmooth_apply g, FourierInvPair.fourier_fourierInv_eq]
  have hnorm (θ : 𝓢(Space d, ℂ)) : ‖schwartzIncl volume θ‖ ^ 2 = ∫ ξ, ‖𝓕 θ ξ‖ ^ 2 := by
    rw [← (fourierUnitary d).norm_map (schwartzIncl volume θ), fourierUnitary_apply,
      schwartzIncl_fourier_eq, norm_schwartzIncl_sq]
  have deriv (i : Fin d) (ξ : Space d) :
      ‖𝓕 (dB i f) ξ‖ ^ 2 =
        (2 * Real.pi) ^ 2 * (inner ℝ ξ (Space.basis i)) ^ 2 * ‖𝓕 f ξ‖ ^ 2 := by
    have ht : (fun x : Space d => inner ℝ x (Space.basis i)).HasTemperateGrowth :=
      ((innerSL ℝ).flip (Space.basis i)).hasTemperateGrowth
    rw [dB, fourier_lineDerivOp_eq, _root_.smul_apply, smulLeftCLM_apply_apply ht]
    simp [mul_pow, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_assoc]
  change _ = ‖schwartzIncl volume f‖ ^ 2 + _ * (2 * kinForm f)
  rw [kinForm, ← mul_assoc 2 (1 / 2 : ℝ), show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
  rw [hnorm f]
  simp_rw [← norm_schwartzIncl_sq (dB _ f), fun i => hnorm (dB i f)]
  rw [norm_schwartzIncl_sq, ← integral_finsetSum _ (fun i _ =>
    integrable_norm_sq_schwartz (𝓕 (dB i f))), ← integral_const_mul, ← integral_add
      (integrable_norm_sq_schwartz _) ((integrable_finsetSum _ fun i _ =>
        integrable_norm_sq_schwartz (𝓕 (dB i f))).const_mul _)]
  apply integral_congr_ae
  refine ae_of_all _ fun ξ => ?_
  simp_rw [deriv, ← Finset.sum_mul, ← Finset.mul_sum, Space.basis.sum_sq_inner_left]
  rw [hf, smulLeftCLM_apply_apply besselInv_temperate, norm_smul, besselInv_norm, mul_pow, inv_pow,
    Real.sq_sqrt (by positivity)]
  field_simp [Real.pi_ne_zero, show (1 + ‖ξ‖ ^ 2) ≠ 0 by positivity]

private lemma exists_source {u : SpaceDHilbertSpace d} (hu : u ∈ SobolevSubmodule d 1) :
    ∃ b, smoothL d b = u ∧ ‖b‖ ^ 2 = ‖u‖ ^ 2 + ((2 * Real.pi) ^ 2)⁻¹ * (2 * formKinetic hu) := by
  obtain ⟨g, b, hg, hx⟩ := exists_formSmooth_tendsto hu
  have hd i : Tendsto (fun n => schwartzIncl volume (dB i (formSmooth (g n)))) atTop
      (𝓝 (formDerivative hu i)) := by
    obtain ⟨v, hv, hl⟩ := smooth_derivatives hg hx i
    have he : v = formDerivative hu i := hv.unique (exists_formDerivative hu i).choose_spec
    rw [← he]; exact hl
  have hk : Tendsto (fun n => kinForm (formSmooth (g n))) atTop (𝓝 (formKinetic hu)) := by
    simp only [kinForm, ← norm_schwartzIncl_sq]
    exact (tendsto_finsetSum _ fun i _ => (hd i).norm.pow 2).const_mul _
  refine ⟨b, tendsto_nhds_unique ?_ hx, tendsto_nhds_unique (hg.norm.pow 2) ?_⟩
  · simpa only [Function.comp_def, smoothL_schwartz] using
      ((smoothL d).continuous.tendsto b).comp hg
  · exact ((hx.norm.pow 2).add ((hk.const_mul 2).const_mul _)).congr
      (fun n => (smooth_identity _).symm)

private def symbolSet (m : Space d → ℂ) (n : ℕ) := {x | ‖m x‖ ≤ n}

private lemma symbolSet_meas {m : Space d → ℂ} (hm : Measurable m) (n : ℕ) :
    MeasurableSet (symbolSet m n) := measurableSet_le hm.norm measurable_const

private lemma symbol_mem {m : Space d → ℂ} (hm : Measurable m) (n : ℕ) :
    MemLp ((symbolSet m n).indicator m) ⊤ volume := by
  apply memLp_top_of_bound (hm.indicator (symbolSet_meas hm n)).aestronglyMeasurable n
  exact ae_of_all _ fun x => by
    by_cases h : x ∈ symbolSet m n
    · rw [Set.indicator_of_mem h]; exact h
    · simp [h]

/-- Multiplication on L² by a measurable symbol cut off where its norm exceeds n. -/
def cutoffMultiplier {m : Space d → ℂ} (hm : Measurable m) (n : ℕ) :
    SpaceDHilbertSpace d →L[ℂ] SpaceDHilbertSpace d := boundedMultiplier (symbol_mem hm n)

private lemma cutoffMultiplier_ae {m : Space d → ℂ} (hm : Measurable m) (n : ℕ)
    (u : SpaceDHilbertSpace d) :
    ⇑(cutoffMultiplier hm n u) =ᵐ[volume] (symbolSet m n).indicator (fun x => m x * u x) := by
  filter_upwards [boundedMultiplier_ae (symbol_mem hm n) u] with x hx
  exact hx.trans (by by_cases h : x ∈ symbolSet m n <;> simp [h])

private lemma eventually_symbolSet (m : Space d → ℂ) (x : Space d) :
    ∀ᶠ n : ℕ in atTop, x ∈ symbolSet m n := by
  obtain ⟨k, hk⟩ := exists_nat_ge ‖m x‖
  exact (eventually_ge_atTop k).mono fun _ hn => hk.trans (Nat.cast_le.mpr hn)

/-- Uniform L² bounds on the cutoffs put the full product in L². -/
theorem memLp_of_cutoffMultiplier_bound {m : Space d → ℂ} (hm : Measurable m)
    (u : SpaceDHilbertSpace d) {C : ℝ} (hb : ∀ n, ‖cutoffMultiplier hm n u‖ ≤ C) :
    MemLp (fun x => m x * u x) 2 volume := by
  have hg := hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)
  refine lt_of_le_of_lt (Lp.eLpNorm_le_of_ae_tendsto
    (u := atTop) (C := ENNReal.ofReal C) (f := fun n : ℕ => ⇑(cutoffMultiplier hm n u)) ?_
    (fun n => Lp.aestronglyMeasurable _) hg ?_) ENNReal.ofReal_lt_top
  · exact Eventually.of_forall fun n => by
      rw [← Lp.eNorm_def, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hb n)
  · filter_upwards [ae_all_iff.mpr (fun n => cutoffMultiplier_ae hm n u)] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_symbolSet m x] with n hn
    rw [hx, Set.indicator_of_mem hn]

private lemma cutoff_integral {m : Space d → ℂ} (hm : Measurable m) (u : SpaceDHilbertSpace d)
    (n : ℕ) :
    ‖cutoffMultiplier hm n u‖ ^ 2 = ∫ x, (symbolSet m n).indicator
      (fun z => ‖m z * u z‖ ^ 2) x := by
  rw [norm_sq_eq_integral]
  apply integral_congr_ae
  filter_upwards [cutoffMultiplier_ae hm n u] with x hx
  rw [hx]; by_cases h : x ∈ symbolSet m n <;> simp [h]

/-- Cutoff squared norms are bounded by and converge to the full quadratic integral. -/
theorem cutoffMultiplier_norm_sq {m : Space d → ℂ} (hm : Measurable m)
    (u : SpaceDHilbertSpace d) (hi : Integrable fun x => ‖m x * u x‖ ^ 2) :
    (∀ n, ‖cutoffMultiplier hm n u‖ ^ 2 ≤ ∫ x, ‖m x * u x‖ ^ 2) ∧
    Tendsto (fun n => ‖cutoffMultiplier hm n u‖ ^ 2) atTop (𝓝 (∫ x, ‖m x * u x‖ ^ 2)) := by
  simp only [cutoff_integral]
  have hdom n x : ‖(symbolSet m n).indicator (fun z => ‖m z * u z‖ ^ 2) x‖ ≤
      ‖m x * u x‖ ^ 2 := by by_cases h : x ∈ symbolSet m n <;> simp [h, sq_nonneg]
  refine ⟨fun n => integral_mono (hi.indicator (symbolSet_meas hm n)) hi
    (fun x => (le_abs_self _).trans (hdom n x)), ?_⟩
  apply tendsto_integral_of_dominated_convergence _ (fun n =>
    (hi.indicator (symbolSet_meas hm n)).aestronglyMeasurable) hi (fun n => ae_of_all _ (hdom n))
  exact ae_of_all _ fun x => tendsto_const_nhds.congr' ((eventually_symbolSet m x).mono
    fun n hn => (Set.indicator_of_mem hn _).symm)

private lemma besselInv_ne (x : Space d) : besselInv x ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [besselInv_norm]; positivity)

/-- The inverse Bessel symbol recovers the Fourier source of a form-domain state. -/
theorem formSource_integral {u : SpaceDHilbertSpace d} (hu : u ∈ SobolevSubmodule d 1) :
    let f := fun ξ => (besselInv ξ)⁻¹ * fourierUnitary d u ξ
    Integrable (fun ξ => ‖f ξ‖ ^ 2) ∧
      (∫ ξ, ‖f ξ‖ ^ 2) = ‖u‖ ^ 2 + ((2 * Real.pi) ^ 2)⁻¹ * (2 * formKinetic hu) := by
  obtain ⟨b, hb, he⟩ := exists_source hu
  have hf : fourierUnitary d u = boundedMultiplier mem_besselInv b := by
    rw [← hb]; exact (fourierUnitary d).apply_symm_apply _
  have hae : (fun ξ => ‖(besselInv ξ)⁻¹ * fourierUnitary d u ξ‖ ^ 2) =ᵐ[volume]
      (fun ξ => ‖b ξ‖ ^ 2) := by
    rw [hf]
    filter_upwards [boundedMultiplier_ae mem_besselInv b] with ξ h
    rw [h, inv_mul_cancel_left₀ (besselInv_ne ξ)]
  exact ⟨((Lp.memLp b).norm.integrable_sq).congr hae.symm,
    (integral_congr_ae hae).trans ((norm_sq_eq_integral b).symm.trans he)⟩

/-- A square-integrable inverse Bessel source gives an H¹ state. -/
theorem mem_form_of_memLp_source (u : SpaceDHilbertSpace d)
    (h : MemLp (fun ξ => (besselInv ξ)⁻¹ * fourierUnitary d u ξ) 2 volume) :
    u ∈ SobolevSubmodule d 1 := by
  let b := h.toLp _
  have he : smoothL d b = u := by
    apply (fourierUnitary d).injective
    change fourierUnitary d ((fourierUnitary d).symm _) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    apply Lp.ext
    filter_upwards [boundedMultiplier_ae mem_besselInv b, h.coeFn_toLp] with ξ hx hy
    exact hx.trans (by rw [show b ξ = _ from hy, mul_inv_cancel_left₀ (besselInv_ne ξ)])
  exact he ▸ smoothL_mem b

private def low (d : ℕ) (R : ℝ) : SpaceDHilbertSpace d →L[ℂ] SpaceDHilbertSpace d :=
  smoothL d ∘L regionCut (s := Metric.closedBall 0 R) Metric.isClosed_closedBall.measurableSet

private lemma low_fourier (R : ℝ) (b : SpaceDHilbertSpace d) :
    ⇑(fourierUnitary d (low d R b)) =ᵐ[volume] fun ξ => besselInv ξ *
      (Metric.closedBall 0 R).indicator ⇑b ξ := by
  change ⇑(fourierUnitary d ((fourierUnitary d).symm _)) =ᵐ[volume] _
  rw [LinearIsometryEquiv.apply_symm_apply]
  filter_upwards [boundedMultiplier_ae mem_besselInv (regionCut
    (s := Metric.closedBall 0 R) Metric.isClosed_closedBall.measurableSet b),
    regionCut_ae (s := Metric.closedBall 0 R) Metric.isClosed_closedBall.measurableSet b]
    with ξ hx hy
  exact hx.trans (by rw [hy])

private lemma low_error {R : ℝ} (hR : 0 < R) (b : SpaceDHilbertSpace d) :
    ‖smoothL d b - low d R b‖ ≤ R⁻¹ * ‖b‖ := by
  rw [← (fourierUnitary d).norm_map, map_sub]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (fourierUnitary d (smoothL d b)) (fourierUnitary d (low d R b)),
    low_fourier R b, boundedMultiplier_ae mem_besselInv b] with ξ h hx hy
  have he : fourierUnitary d (smoothL d b) = boundedMultiplier mem_besselInv b :=
    (fourierUnitary d).apply_symm_apply _
  rw [h, Pi.sub_apply, he, hy, hx]
  by_cases hb : ξ ∈ Metric.closedBall 0 R
  · simp [hb, mul_nonneg (inv_nonneg.mpr hR.le) (norm_nonneg _)]
  · rw [Set.indicator_of_notMem hb, mul_zero, sub_zero, norm_mul, besselInv_norm]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply inv_anti₀ hR
    have hh : R < ‖ξ‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hb
    exact hh.le.trans (Real.le_sqrt_of_sq_le (by linarith))

private def atomic (d : ℕ) : SpaceDQuantumSystem d :=
  ⟨(ℏ : ℝ) ^ 2, by have := ℏ_pos; positivity, fun _ => 0⟩

private lemma low_graph (R : ℝ) (b : SpaceDHilbertSpace d) :
    ∃ h : low d R b ∈ (atomic d).kineticSA.domain,
      ‖(atomic d).kineticSA ⟨_, h⟩‖ ≤ (2 * Real.pi ^ 2 * R ^ 2) * ‖b‖ := by
  let Q := atomic d
  let a := fourierUnitary d (low d R b)
  let C := 2 * Real.pi ^ 2 * R ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hb : ∀ᵐ ξ ∂volume, ‖Q.kineticSymbol ξ * a ξ‖ ≤ C * ‖b ξ‖ := by
    filter_upwards [low_fourier R b] with ξ h
    change a ξ = _ at h
    rw [h, norm_mul, Q.kineticSymbol_atomic rfl, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    by_cases hξ : ξ ∈ Metric.closedBall 0 R
    · have hR : ‖ξ‖ ≤ R := by simpa using hξ
      rw [Set.indicator_of_mem hξ, norm_mul]
      exact mul_le_mul (by dsimp [C]; gcongr)
        (mul_le_of_le_one_left (norm_nonneg _) (besselInv_le _)) (by positivity) hC
    · simp [hξ, mul_nonneg hC (norm_nonneg _)]
  have hm : MemHS (Q.kineticSymbol • ⇑a) volume := by
    apply ((Lp.memLp b).const_smul (C : ℂ)).mono
      (Q.kineticSymbol_continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable a))
    simpa [norm_mul, Real.norm_eq_abs, abs_of_nonneg hC] using hb
  have hd : low d R b ∈ Q.kineticSA.domain :=
    (LinearPMap.mem_unitaryConj_domain_iff (fourierUnitary d).symm _).mpr
      (by rw [LinearIsometryEquiv.symm_symm]; exact hm)
  refine ⟨hd, ?_⟩
  rw [Q.kineticSA_apply, LinearIsometryEquiv.norm_map]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [mulOperator_apply_ae (μ := volume) (f := Q.kineticSymbol) ⟨a, hm⟩, hb]
    with ξ h hξ
  exact (congrArg norm h).le.trans hξ

private lemma local_low {z : ℕ → SpaceDHilbertSpace d} {C : ℝ} (hC : ∀ n, ‖z n‖ ≤ C)
    (hw : ∀ q, Tendsto (fun n => inner ℂ q (z n)) atTop (𝓝 0)) (R : ℝ)
    {s : Set (Space d)} (hs : MeasurableSet s) (hfin : volume s ≠ ⊤) :
    Tendsto (fun n => ‖regionCut hs (low d R (z n))‖) atTop (𝓝 0) := by
  let A := low d R
  choose hD hT using fun n => low_graph R (z n)
  have hweak (q : SpaceDHilbertSpace d) :
      Tendsto (fun n => inner ℂ q (A (z n))) atTop (𝓝 0) := by
    simpa only [← ContinuousLinearMap.adjoint_inner_left] using hw (A.adjoint q)
  have h := (atomic d).tendsto_eLpNorm_indicator_of_weaklyNull rfl hD
    (C := max (‖A‖ * C) (2 * Real.pi ^ 2 * R ^ 2 * C)) (fun n =>
      ⟨((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _))).trans
        (le_max_left _ _), ((hT n).trans (mul_le_mul_of_nonneg_left (hC n) (by positivity))).trans
          (le_max_right _ _)⟩) hweak hs hfin
  have hl := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h
  convert hl using 1
  · funext n
    rw [Lp.norm_def, eLpNorm_congr_ae (regionCut_ae hs _)]
    rfl
  · simp

private lemma local_smooth_of_weak {b : ℕ → SpaceDHilbertSpace d} {w : SpaceDHilbertSpace d}
    {M : ℝ} (hb : ∀ n, ‖b n‖ ≤ M) (hM : ‖w‖ ≤ M)
    (hw : ∀ q, Tendsto (fun n => inner ℂ q (b n)) atTop (𝓝 (inner ℂ q w)))
    {s : Set (Space d)} (hs : MeasurableSet s) (hfin : volume s ≠ ⊤) :
    Tendsto (fun n => ‖regionCut hs (smoothL d (b n) - smoothL d w)‖) atTop (𝓝 0) := by
  have hM₀ := (norm_nonneg w).trans hM
  let z n := b n - w
  have hz n : ‖z n‖ ≤ 2 * M := (norm_sub_le _ _).trans (by linarith [hb n])
  have hweak (q : SpaceDHilbertSpace d) : Tendsto (fun n => inner ℂ q (z n)) atTop (𝓝 0) := by
    simpa only [z, inner_sub_right, sub_self] using (hw q).sub_const (inner ℂ q w)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let R := (2 * M + 1) / (ε / 2)
  have hR : 0 < R := by dsimp [R]; positivity
  have hsmall : R⁻¹ * (2 * M) < ε / 2 := by
    rw [inv_mul_eq_div, div_lt_iff₀ hR]
    dsimp only [R]
    field_simp [show ε ≠ 0 from hε.ne']
    linarith
  filter_upwards [Metric.tendsto_nhds.mp (local_low hz hweak R hs hfin) (ε / 2)
    (by positivity)] with n h
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at h ⊢
  rw [← map_sub]
  change ‖regionCut hs (smoothL d (z n))‖ < ε
  have ht := norm_add_le (regionCut hs (smoothL d (z n) - low d R (z n)))
    (regionCut hs (low d R (z n)))
  rw [← map_add, sub_add_cancel] at ht
  have hd := (norm_regionCut_le hs _).trans ((low_error hR (z n)).trans
    (mul_le_mul_of_nonneg_left (hz n) (inv_nonneg.mpr hR.le)))
  linarith

/-- Bounded sequences in the kinetic form norm admit a locally strongly convergent
subsequence, with an H¹ limit. The same subsequence works on every finite-volume region. -/
theorem exists_subseq_form_local {u : ℕ → SpaceDHilbertSpace d}
    (hu : ∀ n, u n ∈ SobolevSubmodule d 1) {C K : ℝ}
    (hn : ∀ n, ‖u n‖ ≤ C) (hk : ∀ n, formKinetic (hu n) ≤ K) :
    ∃ (φ : ℕ → ℕ) (v : SpaceDHilbertSpace d), StrictMono φ ∧
      ∃ hv : v ∈ SobolevSubmodule d 1,
      ‖v‖ ^ 2 + ((2 * Real.pi) ^ 2)⁻¹ * (2 * formKinetic hv) ≤
        C ^ 2 + ((2 * Real.pi) ^ 2)⁻¹ * (2 * K) ∧
      ∀ (s : Set (Space d)) (hs : MeasurableSet s), volume s ≠ ⊤ →
        Tendsto (fun n => ‖regionCut hs (u (φ n) - v)‖) atTop (𝓝 0) := by
  choose b he hnorm using fun n => exists_source (hu n)
  let M := Real.sqrt (C ^ 2 + ((2 * Real.pi) ^ 2)⁻¹ * (2 * K))
  have hb n : ‖b n‖ ≤ M := by
    apply Real.le_sqrt_of_sq_le
    rw [hnorm]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hn n) 2)
      (mul_le_mul_of_nonneg_left (by linarith [hk n]) (by positivity))
  obtain ⟨φ, w, hφ, hw, hM⟩ := ForMathlib.exists_subseq_weak_tendsto b hb
  have hwenergy : ‖w‖ ^ 2 ≤ C ^ 2 + ((2 * Real.pi) ^ 2)⁻¹ * (2 * K) := by
    have hK : 0 ≤ K := (show 0 ≤ formKinetic (hu 0) by unfold formKinetic; positivity).trans (hk 0)
    calc
      _ ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hM 2
      _ = _ := Real.sq_sqrt (by positivity)
  obtain ⟨w', hw', hnorm'⟩ := exists_source (smoothL_mem w)
  have he' : w' = w := smoothL_injective hw'
  subst w'
  refine ⟨φ, smoothL d w, hφ, smoothL_mem w, hnorm'.symm.le.trans hwenergy, ?_⟩
  intro s hs hfin
  simpa only [← he] using local_smooth_of_weak (fun n => hb (φ n)) hM hw hs hfin

/-- On a finite-volume region a single finite-dimensional subspace approximates every H¹
state, with squared error controlled by its squared form norm. -/
theorem exists_subspace_regionCut {s : Set (Space d)} (hs : MeasurableSet s)
    (hfin : volume s ≠ ⊤) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (V : Submodule ℂ (SpaceDHilbertSpace d)) (_ : FiniteDimensional ℂ V),
      ∀ (u : SpaceDHilbertSpace d) (hu : u ∈ SobolevSubmodule d 1),
        ∃ v ∈ V, ‖regionCut hs u - v‖ ^ 2 ≤ δ ^ 2 *
          (‖u‖ ^ 2 + ((2 * Real.pi) ^ 2)⁻¹ * (2 * formKinetic hu)) := by
  classical
  let A := (regionCut hs).comp (smoothL d)
  let B := Metric.closedBall (0 : SpaceDHilbertSpace d) 1
  have hc : IsSeqCompact (A '' B) := by
    intro x hx
    choose b hb he using hx
    have hn n : ‖b n‖ ≤ 1 := by simpa [B] using hb n
    obtain ⟨φ, w, hφ, hw, hM⟩ := ForMathlib.exists_subseq_weak_tendsto b hn
    refine ⟨A w, ⟨w, by simpa [B] using hM, rfl⟩, φ, hφ, ?_⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Function.comp_apply, ← he, A, ContinuousLinearMap.comp_apply, ← map_sub] using
      local_smooth_of_weak (fun n => hn (φ n)) hM hw hs hfin
  obtain ⟨t, ht, hcover⟩ := Metric.totallyBounded_iff.mp hc.totallyBounded δ hδ
  let V := Submodule.span ℂ t
  refine ⟨V, FiniteDimensional.span_of_finite ℂ ht, ?_⟩
  intro u hu
  obtain ⟨b, rfl, he⟩ := exists_source hu
  rw [← he]
  by_cases hb : b = 0
  · exact ⟨0, V.zero_mem, by simp [hb]⟩
  have hp := norm_pos_iff.mpr hb
  let c : ℂ := ↑‖b‖
  have hn : ‖c‖ = ‖b‖ := by simp [c]
  have hc₀ : c ≠ 0 := by simpa [c] using hp.ne'
  have hball : c⁻¹ • b ∈ B := by simp [B, norm_smul, hn, hp.ne']
  obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hcover ⟨_, hball, rfl⟩)
  obtain ⟨hyt, hdist⟩ := Set.mem_iUnion.mp hy
  refine ⟨c • y, V.smul_mem c (Submodule.subset_span hyt), ?_⟩
  have hd : ‖A (c⁻¹ • b) - y‖ ≤ δ := by simpa [dist_eq_norm] using (Metric.mem_ball.mp hdist).le
  have hscaled := mul_le_mul_of_nonneg_left hd (norm_nonneg c)
  rw [← norm_smul, smul_sub, ← map_smul, smul_smul, mul_inv_cancel₀ hc₀, one_smul, hn] at hscaled
  calc
    _ ≤ (‖b‖ * δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hscaled 2
    _ = _ := by ring

end QM.Schrodinger.HVZ
