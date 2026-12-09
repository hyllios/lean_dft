/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Schrodinger.Molecular
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Coulomb multipliers on the molecular form domain

## Main results

* `CoulombTerm.memHS_smul_of_memH1` extends the Schwartz-core Hardy estimate to
  the Fourier Sobolev submodule of order one.
-/

noncomputable section

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem
open MeasureTheory SchwartzMap SpaceDHilbertSpace Filter Topology Constants
open scoped FourierTransform ENNReal

namespace QM.Schrodinger

variable {d : ℕ}

/-- Inverse order-one Bessel weight in frequency space. -/
def besselInv (ξ : Space d) : ℂ := ((1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ)

lemma besselInv_temperate : (besselInv (d := d)).HasTemperateGrowth := by
  unfold besselInv; fun_prop

lemma besselInv_norm (ξ : Space d) : ‖besselInv ξ‖ = (Real.sqrt (1 + ‖ξ‖ ^ 2))⁻¹ := by
  rw [besselInv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
  congr 1; ring

lemma besselInv_le (ξ : Space d) : ‖besselInv ξ‖ ≤ 1 := by
  rw [besselInv_norm]
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg ‖ξ‖]))

lemma mem_besselInv : MemLp (besselInv (d := d)) ⊤ volume :=
  memLp_top_of_bound besselInv_temperate.1.continuous.aestronglyMeasurable 1
    (ae_of_all _ besselInv_le)

/-- Divide a Schwartz function by the order-one Bessel weight and Fourier invert. -/
def formSmooth : 𝓢(Space d, ℂ) →L[ℂ] 𝓢(Space d, ℂ) :=
  (FourierTransform.fourierInvCLM ℂ _) ∘L smulLeftCLM ℂ besselInv

lemma formSmooth_apply (g : 𝓢(Space d, ℂ)) :
    formSmooth g = 𝓕⁻ (smulLeftCLM ℂ besselInv g) := rfl

lemma deriv_formSmooth_le (g : 𝓢(Space d, ℂ)) (i : Fin d) :
    ‖schwartzIncl volume (LineDeriv.lineDerivOp (Space.basis i) (formSmooth g))‖ ≤
      ‖(2 * Real.pi * Complex.I : ℂ)‖ * ‖schwartzIncl volume g‖ := by
  rw [← (fourierUnitary d).norm_map (schwartzIncl volume _), fourierUnitary_apply,
    schwartzIncl_fourier_eq, fourier_lineDerivOp_eq]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [schwartzIncl_coe_ae _, schwartzIncl_coe_ae g] with ξ h₁ h₂
  have htemp : (fun x : Space d => inner ℝ x (Space.basis i)).HasTemperateGrowth :=
    ((innerSL ℝ).flip (Space.basis i)).hasTemperateGrowth
  rw [h₁, h₂, _root_.smul_apply, smulLeftCLM_apply_apply htemp, formSmooth_apply,
    FourierInvPair.fourier_fourierInv_eq, smulLeftCLM_apply_apply besselInv_temperate,
    norm_smul, norm_smul, norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [← mul_assoc, besselInv_norm, Real.norm_eq_abs]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [← div_eq_mul_inv, div_le_one (Real.sqrt_pos.mpr (by positivity))]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [Space.basis.norm_eq_one, mul_one]
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- Every H¹ state admits smoothed Schwartz approximants with convergent L² coefficients. -/
theorem exists_formSmooth_tendsto {u : SpaceDHilbertSpace d} (hu : u ∈ SobolevSubmodule d 1) :
    ∃ (g : ℕ → 𝓢(Space d, ℂ)) (b : SpaceDHilbertSpace d),
      Tendsto (fun n => schwartzIncl volume (g n)) atTop (𝓝 b) ∧
      Tendsto (fun n => schwartzIncl volume (formSmooth (g n))) atTop (𝓝 u) := by
  rw [mem_sobolevSubmodule_iff, TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier,
    Lp.fourier_toTemperedDistribution_eq] at hu
  obtain ⟨b, hb⟩ := hu
  let a := fourierUnitary d u
  change TemperedDistribution.smulLeftCLM ℂ
    (fun ξ : Space d => (((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ))
    (a : 𝓢'(Space d, ℂ)) = b at hb
  have ha : a = (mem_besselInv (d := d)).toLp _ • b := by
    apply LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot
      (F := ℂ) (μ := (volume : Measure (Space d))) (p := 2))
    change (a : 𝓢'(Space d, ℂ)) =
      (((mem_besselInv (d := d)).toLp _ • b : Lp ℂ 2 volume) : 𝓢'(Space d, ℂ))
    rw [Lp.toTemperedDistribution_smul_eq besselInv_temperate, ← hb,
      TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (by fun_prop) besselInv_temperate]
    have cancel : (fun ξ : Space d => (((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
        besselInv = fun _ => 1 := by
      funext ξ
      simp only [Pi.mul_apply, besselInv, ← Complex.ofReal_mul,
        ← Real.rpow_add (by positivity : 0 < 1 + ‖ξ‖ ^ 2)]
      norm_num
    rw [cancel, TemperedDistribution.smulLeftCLM_const, one_smul]
  obtain ⟨x, hx, hxb⟩ := mem_closure_iff_seq_limit.mp ((SchwartzSubmodule.dense d volume) b)
  choose g hg using hx
  change ∀ n, schwartzIncl volume (g n) = x n at hg
  refine ⟨g, b, by simpa only [hg] using hxb, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) _ (tendsto_iff_norm_sub_tendsto_zero.mp hxb)
  intro n
  change ‖schwartzIncl volume (formSmooth (g n)) - u‖ ≤ ‖x n - b‖
  have hmap : fourierUnitary d (schwartzIncl volume (formSmooth (g n))) =
      schwartzIncl volume (smulLeftCLM ℂ besselInv (g n)) := by
    simp only [formSmooth_apply, fourierUnitary_apply, schwartzIncl_fourier_eq,
      FourierInvPair.fourier_fourierInv_eq]
  rw [← (fourierUnitary d).norm_map (schwartzIncl volume _ - u), map_sub, hmap]
  change ‖schwartzIncl volume _ - a‖ ≤ _
  have hae := Lp.coeFn_lpSMul (r := 2) ((mem_besselInv (d := d)).toLp _) b
  apply (Lp.norm_le_mul_norm_of_ae_le_mul (c := 1) ?_).trans_eq (one_mul _)
  filter_upwards [Lp.coeFn_sub (schwartzIncl volume (smulLeftCLM ℂ besselInv (g n))) a,
    Lp.coeFn_sub (x n) b, schwartzIncl_coe_ae (smulLeftCLM ℂ besselInv (g n)),
    hg n ▸ schwartzIncl_coe_ae (g n), (ha ▸ hae : (a : Space d → ℂ) =ᵐ[volume] _),
    (mem_besselInv (d := d)).coeFn_toLp] with ξ h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, h₂, Pi.sub_apply, Pi.sub_apply, h₃, h₄, h₅, Pi.smul_apply', h₆,
    smulLeftCLM_apply_apply besselInv_temperate, ← smul_sub, norm_smul]
  gcongr
  exact besselInv_le _

private lemma h1_approx {u : SpaceDHilbertSpace d} (hu : u ∈ SobolevSubmodule d 1) :
    ∃ (f : ℕ → 𝓢(Space d, ℂ)) (B : ℝ),
      Tendsto (fun n => schwartzIncl volume (f n)) atTop (𝓝 u) ∧
      ∀ᶠ n in atTop, ∀ i : Fin d,
        ‖schwartzIncl volume (LineDeriv.lineDerivOp (Space.basis i) (f n))‖ ≤ B := by
  obtain ⟨g, b, hg, hu⟩ := exists_formSmooth_tendsto hu
  refine ⟨fun n => formSmooth (g n), ‖(2 * Real.pi * Complex.I : ℂ)‖ * (‖b‖ + 1), hu, ?_⟩
  filter_upwards [hg.norm.eventually (gt_mem_nhds (show ‖b‖ < ‖b‖ + 1 by linarith))]
    with n hn i
  exact (deriv_formSmooth_le _ i).trans (mul_le_mul_of_nonneg_left hn.le (norm_nonneg _))

/-- Multiplication by a molecular Coulomb term sends every H¹ wavefunction to L². -/
theorem CoulombTerm.memHS_smul_of_memH1 (t : CoulombTerm d) {u : SpaceDHilbertSpace d}
    (hu : u ∈ SobolevSubmodule d 1) : MemHS ((Complex.ofReal ∘ t.toFun) • ⇑u) volume := by
  obtain ⟨f, B, hfu, hB⟩ := h1_approx hu
  let Q : SpaceDQuantumSystem d := ⟨1, one_pos, fun _ => 0⟩
  let A := t.kappa Q * ((ℏ : ℝ) ^ 2 / (2 * Q.m) * ∑ _ : Fin d, B ^ 2)
  have bound : ∀ᶠ n in atTop, ‖SpaceDHilbertSpace.mk (t.memHS_smul (f n))‖ ≤ Real.sqrt A := by
    filter_upwards [hB] with n hn
    apply Real.le_sqrt_of_sq_le
    have h := t.norm_sq_le Q (f n)
    rw [Q.re_inner_kineticOperator] at h
    exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hn i) 2)
      (by have := Q.m_pos; positivity)) (t.kappa_nonneg Q))
  obtain ⟨s, hs, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hfu).exists_seq_tendsto_ae
  let m := Complex.ofReal ∘ t.toFun
  have hm : AEStronglyMeasurable m volume :=
    (Complex.measurable_ofReal.comp t.measurable_toFun).aestronglyMeasurable
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := Real.sqrt A))
  apply Lp.eLpNorm_le_of_ae_tendsto (u := atTop (α := ℕ)) (C := ENNReal.ofReal (Real.sqrt A))
    (f := fun n => m • ⇑(schwartzIncl volume (f (s n)))) _
    (fun n => (t.memHS_smul _).aestronglyMeasurable) (hm.smul (Lp.aestronglyMeasurable u))
  · filter_upwards [hlim] with x hx
    exact hx.const_mul (m x)
  · filter_upwards [hs.tendsto_atTop.eventually bound] with n hn
    rw [← Lp.eNorm_toLp (t.memHS_smul (f (s n))), ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hn

end QM.Schrodinger
