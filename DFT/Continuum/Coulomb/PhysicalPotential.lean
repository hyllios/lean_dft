/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Coulomb.ConstrainedSearch
import ForMathlib.Analysis.Sobolev.DenseCore
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-!
# Physical potentials on the molecular form domain

## Main results

Every L^(3 / 2) potential pairs absolutely with the one-body density of every normalized
antisymmetric molecular H¹ trial. The three-dimensional Sobolev estimate applies in each
electron coordinate, with the other coordinates fixed.
-/

noncomputable section
open MeasureTheory Filter Topology QuantumMechanics QM.Schrodinger.Kato QM.Schrodinger.HVZ
open QuantumMechanics.SpaceDQuantumSystem QuantumMechanics.SpaceDHilbertSpace QM.Schrodinger
open scoped ENNReal NNReal SchwartzMap
namespace DFT.Continuum.Coulomb
variable {N : ℕ}

private lemma sq_eLp {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f : X → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hf

private def injection (i : Fin N) : R3 →L[ℝ] Space (N * 3) :=
  LinearMap.toContinuousLinearMap {
    toFun := posAdj i
    map_add' := fun x y => by simp [posAdj, add_smul, Finset.sum_add_distrib]
    map_smul' := fun c x => by simp [posAdj, Finset.smul_sum, mul_smul] }

private lemma slice_bound (i : Fin N) (y : OtherSpace i) (f : 𝓢(Space (N * 3), ℂ))
    (hf : HasCompactSupport (f : Space (N * 3) → ℂ)) (m : R3 → ℝ) (hm : MemLp m 3 volume) :
    (∫⁻ r, ‖m r • f (embedPos i r y)‖ₑ ^ 2) ≤
      (eLpNorm m 3 volume * Sobolev.sobolevConstant)^2 *
        (3 * ∑ a : Fin 3, ∫⁻ r, ‖dB (idx i a) f (embedPos i r y)‖ₑ ^ 2) := by
  let J := fun r => embedPos i r y
  let g := fun r => f (J r)
  have hJ (r) : HasFDerivAt J (injection i) r :=
    (injection i).hasFDerivAt.add_const (otherAdj i y)
  have hJc : ContDiff ℝ 1 J := (injection i).contDiff.add contDiff_const
  have hg : ContDiff ℝ 1 g := (f.smooth 1).comp hJc
  have hi : Isometry J := Isometry.of_dist_eq fun a b => by
    simpa [dist_eq_norm, J] using norm_embedPos_sub i a b y
  have hgc : HasCompactSupport g := HasCompactSupport.intro
    (hi.isClosedEmbedding.isCompact_preimage hf) (fun x hx => image_eq_zero_of_notMem_tsupport (f := (f : Space (N * 3) → ℂ)) hx)
  have hder (r) : ‖fderiv ℝ g r‖ ^ 2 ≤ 3 * ∑ a : Fin 3, ‖dB (idx i a) f (J r)‖ ^ 2 := by
    have hl := (f.differentiable (J r)).hasFDerivAt.comp r (hJ r)
    have hop : ‖fderiv ℝ g r‖ ≤ ∑ a : Fin 3, ‖dB (idx i a) f (J r)‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      intro v
      rw [show fderiv ℝ g r = _ from hl.fderiv]
      change ‖fderiv ℝ (⇑f) (J r) (posAdj i v)‖ ≤ _
      simp only [posAdj, map_sum, map_smul, ← dB_apply, Finset.sum_mul]
      apply (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v a) (norm_nonneg _)
    apply (pow_le_pow_left₀ (norm_nonneg _) hop 2).trans
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 3 => (1:ℝ))
      (fun a => ‖dB (idx i a) f (J r)‖)
  have hder' (r) : ‖fderiv ℝ g r‖ₑ ^ 2 ≤ 3 * ∑ a : Fin 3, ‖dB (idx i a) f (J r)‖ₑ ^ 2 := by
    simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)] using ENNReal.ofReal_le_ofReal (hder r)
  have : ENNReal.HolderTriple (3:ℝ≥0∞) 6 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num, by norm_num, by norm_num⟩
  have h := (eLpNorm_smul_le_mul_eLpNorm (r := 2) hm.aestronglyMeasurable
    hg.continuous.aestronglyMeasurable (q := 6) (p := 3)).trans
    (mul_le_mul_right (Sobolev.smooth_sobolev_bound hg hgc) _)
  rw [← mul_assoc] at h
  have h2 := pow_le_pow_left' h 2
  rw [mul_pow, sq_eLp (hm.aestronglyMeasurable.smul hg.continuous.aestronglyMeasurable),
    sq_eLp (hg.continuous_fderiv (by decide)).aestronglyMeasurable] at h2
  apply h2.trans (mul_le_mul_right ?_ _)
  apply (lintegral_mono hder').trans_eq
  rw [lintegral_const_mul' _ _ (by norm_num), lintegral_finsetSum]
  intro a _
  exact (((dB (idx i a) f).continuous.comp hJc.continuous).eNorm.measurable.pow_const _)

private lemma compact_bound (i : Fin N) (f : 𝓢(Space (N * 3), ℂ))
    (hf : HasCompactSupport (f : Space (N * 3) → ℂ)) {m : R3 → ℝ}
    (hm : MemLp m 3 volume) (hmm : Measurable m) :
    (∫⁻ x, ‖m (pos i x) • f x‖ₑ ^ 2) ≤
      (eLpNorm m 3 volume * Sobolev.sobolevConstant)^2 *
        (3 * ∑ a : Fin 3, ‖schwartzIncl volume (dB (idx i a) f)‖ₑ ^ 2) := by
  have split (F : Space (N * 3) → ℝ≥0∞) (hF : Measurable F) :
      ∫⁻ x, F x = ∫⁻ y : OtherSpace i, ∫⁻ r : R3, F (embedPos i r y) := by
    rw [← (measurePreserving_embedPos i).lintegral_comp_emb
      ((embedEquiv i).toHomeomorph.toMeasurableEquiv.measurableEmbedding.comp
        (MeasurableEquiv.toLp 2 (R3 × OtherSpace i)).measurableEmbedding)]
    exact lintegral_prod_symm' _ (hF.comp (continuous_embedPos i).measurable)
  have hpos : Measurable (pos i) := (posCLM i).continuous.measurable
  rw [split _ (by fun_prop)]
  simp only [pos_embedPos_self]
  apply (lintegral_mono fun y => slice_bound i y f hf m hm).trans_eq
  have hmeas (a : Fin 3) : Measurable (fun y : OtherSpace i =>
      ∫⁻ r : R3, ‖dB (idx i a) f (embedPos i r y)‖ₑ ^ 2) :=
    (((dB (idx i a) f).continuous.comp (continuous_embedPos i)).eNorm.measurable.pow_const 2).lintegral_prod_left'
  rw [lintegral_const_mul' _ _ (by finiteness [hm.eLpNorm_lt_top]),
    lintegral_const_mul' _ _ (by norm_num), lintegral_finsetSum _ (fun a _ => hmeas a)]
  congr 2
  apply Finset.sum_congr rfl
  intro a _
  rw [← split (fun x => ‖dB (idx i a) f x‖ₑ ^ 2) (by fun_prop)]
  have he := sq_eLp ((dB (idx i a) f).continuous.aestronglyMeasurable (μ := volume))
  rw [← he]
  exact congrArg (· ^ 2) (Lp.eNorm_toLp ((dB (idx i a) f).memLp 2 volume)).symm

private lemma compact_approx (u : MolecularFormTrial N) :
    ∃ f : ℕ → 𝓢(Space (N * 3), ℂ), (∀ n, HasCompactSupport (f n : Space (N * 3) → ℂ)) ∧
      Tendsto (fun n => schwartzIncl volume (f n)) atTop (𝓝 u.state.val) ∧ ∀ j,
      Tendsto (fun n => schwartzIncl volume (dB j (f n))) atTop (𝓝 (formDerivative u.memH1 j)) := by
  let G (f : 𝓢(Space (N * 3), ℂ)) := (schwartzIncl volume f, fun j => schwartzIncl volume (dB j f))
  have hG : Continuous G := by
    apply (schwartzIncl volume).continuous.prodMk
    apply continuous_pi
    intro j
    exact (schwartzIncl volume).continuous.comp (LineDeriv.continuous_lineDerivOp (Space.basis j))
  let C := G '' {f | HasCompactSupport (f : Space (N * 3) → ℂ)}
  obtain ⟨g, _, htu, htd⟩ := exists_fermionic_form_approx u.memH1 u.state.property u.normalized
  have ht : Tendsto (fun n => G (g n)) atTop (𝓝 (u.state.val, formDerivative u.memH1)) :=
    htu.prodMk_nhds (tendsto_pi_nhds.mpr htd)
  have hc : (u.state.val, formDerivative u.memH1) ∈ closure C :=
    isClosed_closure.mem_of_tendsto ht (Eventually.of_forall fun n =>
      mem_closure_image hG.continuousAt (SchwartzMap.dense_hasCompactSupport (g n)))
  obtain ⟨z, hz, hlim⟩ := mem_closure_iff_seq_limit.mp hc
  choose f hf he using hz
  have ht' : Tendsto (fun n => G (f n)) atTop (𝓝 (u.state.val, formDerivative u.memH1)) := by
    simpa only [he] using hlim
  exact ⟨f, hf, (continuous_fst.tendsto _).comp ht', fun j =>
    ((continuous_apply j).comp continuous_snd |>.tendsto _).comp ht'⟩

/-- An L^(3 / 2) potential pairs absolutely with every molecular H¹ trial density. -/
theorem MolecularFormTrial.integrable_potential_density (u : MolecularFormTrial N)
    (v : Lp ℝ (3 / 2) (volume : Measure R3)) :
    Integrable fun x => v x * u.densityL1 x := by
  let m := fun x => Real.sqrt |v x|
  have hm : MemLp m 3 volume := by
    have := (Lp.memLp v).norm_rpow_div (1 / 2)
    convert! this using 1 <;> norm_num [div_eq_mul_inv]
    ext x
    simp [m, Real.sqrt_eq_rpow]
    rw [mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
  have hmm : Measurable m := Real.continuous_sqrt.measurable.comp (continuous_abs.measurable.comp (Lp.stronglyMeasurable v).measurable)
  obtain ⟨f, hf, htu, htd⟩ := compact_approx u
  choose K hK using fun j => (htd j).norm.bddAbove_range
  obtain ⟨φ, hφ, hpoint⟩ := (tendstoInMeasure_of_tendsto_Lp htu).exists_seq_tendsto_ae
  apply Integrable.congr _ (u.coe_densityL1.symm.mono fun x hx => congrArg (v x * ·) hx)
  apply (oneDensity_pairing_of_integrable (ψt := ⇑u.state.val) ?_).1
  intro i
  have hmpos : Measurable fun x => m (pos i x) := hmm.comp (posCLM i).continuous.measurable
  let F (n : ℕ) (x : Space (N * 3)) := ‖m (pos i x) • f (φ n) x‖ₑ ^ 2
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop
      (𝓝 (‖m (pos i x) • u.state.val x‖ₑ ^ 2)) := by
    filter_upwards [hpoint, ae_all_iff.mpr (fun n => schwartzIncl_coe_ae (f (φ n)))] with x hx he
    apply (((ENNReal.continuous_pow 2).tendsto _).comp (hx.const_smul (m (pos i x))).eNorm).congr
    exact fun n => by simp [F, he n]
  let B := (eLpNorm m 3 volume * Sobolev.sobolevConstant)^2 *
        (3 * ∑ a : Fin 3, ENNReal.ofReal (K (idx i a)) ^ 2)
  have hbd (n) : ∫⁻ x, F n x ≤ B := by
    apply (compact_bound i _ (hf _) hm hmm).trans
    dsimp [B]
    gcongr with a
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hK _ ⟨_, rfl⟩)
  have hint : (∫⁻ x, ‖m (pos i x) • u.state.val x‖ₑ ^ 2) < ⊤ := by
    apply lt_of_le_of_lt (b := B) _ (by
      apply ENNReal.mul_lt_top _ (ENNReal.mul_lt_top (by norm_num) (ENNReal.sum_lt_top.mpr
        fun _ _ => ENNReal.pow_lt_top (by simp)))
      exact ENNReal.pow_lt_top (ENNReal.mul_lt_top hm.eLpNorm_lt_top ENNReal.coe_lt_top))
    calc
      _ = ∫⁻ x, liminf (fun n => F n x) atTop := lintegral_congr_ae (hlim.mono fun _ hx => hx.liminf_eq.symm)
      _ ≤ liminf (fun n => ∫⁻ x, F n x) atTop := lintegral_liminf_le' fun n =>
        ((hmpos.smul (f (φ n)).continuous.measurable).eNorm.pow_const 2).aemeasurable
      _ ≤ B := by simpa using liminf_le_liminf (f := atTop) (Eventually.of_forall hbd)
  have hmeas : AEStronglyMeasurable (fun x => m (pos i x) • u.state.val x) volume := hmpos.aestronglyMeasurable.smul (Lp.aestronglyMeasurable u.state.val)
  have hmem : MemLp (fun x => m (pos i x) • u.state.val x) 2 volume := by
    rw [← sq_eLp hmeas] at hint
    exact (ENNReal.pow_lt_top_iff.mp hint).resolve_right (by decide)
  apply ((memLp_two_iff_integrable_sq_norm hmeas).mp hmem).mono'
    (((Lp.stronglyMeasurable v).measurable.comp (posCLM i).continuous.measurable).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable u.state.val).norm.pow 2))
  filter_upwards with x
  simp [m, mul_pow, Real.norm_eq_abs, Real.sq_sqrt]

end DFT.Continuum.Coulomb
