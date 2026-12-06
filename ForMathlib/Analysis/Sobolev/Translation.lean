/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import ForMathlib.Analysis.InnerProductSpace.WeakHilbertLimit
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Weak directional derivatives and translations in L²

## Main results

* `MeasureTheory.HasL2DirectionalDerivative` uses integration by parts against smooth
  compactly supported tests with values in a real Hilbert space.
* `HasL2DirectionalDerivative.norm_translate_sub_le` bounds translation differences.
* `exists_hasL2DirectionalDerivative_of_translate_le` recovers the weak derivative
  from a uniform bound on the difference quotients.
-/

noncomputable section

namespace MeasureTheory

open Set Filter Topology
open scoped Pointwise ContDiff

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Distributional directional derivative represented by an L² function. -/
def HasL2DirectionalDerivative (w : E) (u v : Lp H 2 μ) : Prop :=
  ∀ φ : E → H, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, inner ℝ (fderiv ℝ φ x w) (u x) ∂μ) = -(∫ x, inner ℝ (φ x) (v x) ∂μ)

variable [IsLocallyFiniteMeasure μ]

private lemma test_inner_integral {φ : E → H} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (u : Lp H 2 μ) :
    inner ℝ ((hφ.memLp_of_hasCompactSupport hc).toLp φ : Lp H 2 μ) u =
      ∫ x, inner ℝ (φ x) (u x) ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(hφ.memLp_of_hasCompactSupport (μ := μ) (p := 2) hc).coeFn_toLp] with x hx
  rw [hx]

private lemma test_pairing_hasDerivAt {φ : E → H} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (u : Lp H 2 μ) (w : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x, inner ℝ (φ (x + s • w)) (u x) ∂μ)
      (∫ x, inner ℝ (fderiv ℝ φ (x + t • w) w) (u x) ∂μ) t := by
  let D := fun y => fderiv ℝ φ y w
  have hd : Continuous D := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hd' : HasCompactSupport D := hc.fderiv_apply ℝ w
  obtain ⟨M, hM⟩ := hd'.exists_bound_of_continuous hd
  let K := (fun p : E × ℝ => p.1 - p.2 • w) '' (tsupport D ×ˢ Icc (t - 1) (t + 1))
  have hK : IsCompact K :=
    (IsCompact.prod hd' isCompact_Icc).image
      (continuous_fst.sub (continuous_snd.smul continuous_const))
  have hct (s : ℝ) : Continuous (fun x => φ (x + s • w)) :=
    hφ.continuous.comp (continuous_add_const _)
  have hc' (s : ℝ) : HasCompactSupport (fun x => φ (x + s • w)) :=
    hc.comp_homeomorph (Homeomorph.addRight _)
  have hm := (hct t).memLp_of_hasCompactSupport (μ := μ) (p := 2) (hc' t)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => inner ℝ (φ (x + s • w)) (u x))
    (F' := fun s x => inner ℝ (D (x + s • w)) (u x))
    (bound := K.indicator (fun x => M * ‖u x‖))
    (Ioo_mem_nhds (sub_one_lt t) (lt_add_one t)) _ _ _ _ _ _).2
  · exact .of_forall fun s => (hct s).aestronglyMeasurable.inner (Lp.aestronglyMeasurable u)
  · apply (L2.integrable_inner (𝕜 := ℝ) (hm.toLp _) u).congr
    filter_upwards [hm.coeFn_toLp] with x hx
    rw [hx]
  · exact (hd.comp (continuous_add_const _)).aestronglyMeasurable.inner (Lp.aestronglyMeasurable u)
  · filter_upwards with x s hs
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))
    · have hnot : x + s • w ∉ tsupport D := fun hy => hx (by
        exact ⟨(x + s • w, s), ⟨hy, mem_Icc_of_Ioo hs⟩, add_sub_cancel_right _ _⟩)
      simp [image_eq_zero_of_notMem_tsupport hnot, indicator_of_notMem hx]
  · rw [integrable_indicator_iff hK.measurableSet]
    have hi := ((Lp.memLp u).norm.locallyIntegrable (by norm_num)).integrableOn_isCompact hK
    exact hi.const_mul M
  · filter_upwards with x s _
    have ha : HasDerivAt (fun r : ℝ => x + r • w) w s := by
      simpa using ((hasDerivAt_id s).smul_const w).const_add x
    have hb := (hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s ha
    simpa [D] using hb.inner (𝕜 := ℝ) (hasDerivAt_const s (u x))

variable [μ.IsAddRightInvariant]

/-- Pullback by a translation, acting isometrically on L² classes. -/
def Lp.translateL2 (u : Lp H 2 μ) (a : E) : Lp H 2 μ :=
  Lp.compMeasurePreserving _ (measurePreserving_add_right μ a) u

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [IsLocallyFiniteMeasure μ] in
private lemma translate_pairing {z : Lp H 2 μ} {φ : E → H} (hz : z =ᵐ[μ] φ)
    (u : Lp H 2 μ) (a : E) :
    (∫ x, inner ℝ (φ (x + a)) (u x) ∂μ) = inner ℝ z (Lp.translateL2 u (-a)) := by
  rw [L2.inner_def, ← integral_add_right_eq_self (μ := μ)
    (fun x => inner ℝ (z x) (Lp.translateL2 u (-a) x)) a]
  have h := (Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right μ (-a))).and hz
  apply integral_congr_ae
  filter_upwards [(measurePreserving_add_right μ a).quasiMeasurePreserving.ae h]
    with x ⟨hu, he⟩
  simp_all [Lp.translateL2]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [InnerProductSpace ℝ H] [IsLocallyFiniteMeasure μ] in
@[simp] private lemma translate_zero (u : Lp H 2 μ) : Lp.translateL2 u 0 = u := by
  apply Lp.ext
  simpa [Lp.translateL2, Function.comp_def] using
    Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right μ 0)

/-- An L² weak derivative controls every translation in its direction with constant one. -/
theorem HasL2DirectionalDerivative.norm_translate_sub_le {u v : Lp H 2 μ} {w : E}
    (hv : HasL2DirectionalDerivative w u v) (h : ℝ) :
    ‖Lp.translateL2 u (h • w) - u‖ ≤ |h| * ‖v‖ := by
  let δ := Lp.translateL2 u (h • w) - u
  have bound (z : Lp H 2 μ) : |inner ℝ z δ| ≤ ‖z‖ * (|h| * ‖v‖) := by
    apply (Lp.dense_hasCompactSupport_contDiff (μ := μ) (p := 2) (by simp)).induction
      (P := fun z : Lp H 2 μ => |inner ℝ z δ| ≤ ‖z‖ * (|h| * ‖v‖)) _ _ z
    · rintro z ⟨φ, hz, hc, hφ⟩
      let F := fun s : ℝ => ∫ x, inner ℝ (φ (x + s • w)) (u x) ∂μ
      have hd (s : ℝ) : HasDerivAt F (-inner ℝ z (Lp.translateL2 v (-(s • w)))) s := by
        have htest := hv (fun x => φ (x + s • w))
          (hφ.comp (contDiff_id.add contDiff_const)) (hc.comp_homeomorph (Homeomorph.addRight _))
        apply (test_pairing_hasDerivAt hφ hc u w s).congr_deriv
        simpa only [fderiv_comp_add_right, translate_pairing hz v] using htest
      have hbound (s : ℝ) : ‖deriv F s‖ ≤ ‖z‖ * ‖v‖ := by
        rw [(hd s).deriv, norm_neg]
        simpa [Lp.translateL2] using norm_inner_le_norm (𝕜 := ℝ) z (Lp.translateL2 v (-(s • w)))
      have hm := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun s _ => (hd s).differentiableAt) (fun s _ => hbound s)
        (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-h))
      simpa [F, translate_pairing hz, δ, inner_sub_right, Real.norm_eq_abs, mul_left_comm,
        mul_comm, mul_assoc] using hm
    · exact isClosed_le (continuous_id.inner continuous_const).abs
        (continuous_norm.mul continuous_const)
  have hb := bound δ
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), sq] at hb
  by_cases hn : ‖δ‖ = 0
  · change ‖δ‖ ≤ _
    rw [hn]
    positivity
  · exact le_of_mul_le_mul_left hb (lt_of_le_of_ne (norm_nonneg δ) (Ne.symm hn))

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [IsLocallyFiniteMeasure μ] in
/-- Squared L² norm of a translation difference in terms of any representative. -/
theorem Lp.norm_translate_sub_sq {f : E → H} (u : Lp H 2 μ) (hu : u =ᵐ[μ] f) (a : E) :
    ‖Lp.translateL2 u a - u‖ ^ 2 = ∫ x, ‖f (x + a) - f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (Lp.translateL2 u a) u,
    Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right μ a),
    (measurePreserving_add_right μ a).quasiMeasurePreserving.ae hu, hu] with x hd ht ha hx
  rw [real_inner_self_eq_norm_sq, hd, Pi.sub_apply]
  change ‖(Lp.compMeasurePreserving _ _ u) x - u x‖ ^ 2 = _
  rw [ht, Function.comp_apply, ha, hx]

/-- Uniform L² bounds on directional difference quotients produce an L² weak derivative
with the same bound. -/
theorem exists_hasL2DirectionalDerivative_of_translate_le [CompleteSpace H]
    [TopologicalSpace.SeparableSpace (Lp H 2 μ)] (u : Lp H 2 μ) (w : E) (R : ℝ)
    (hR : ∀ t : ℝ, ‖Lp.translateL2 u (t • w) - u‖ ≤ |t| * R) :
    ∃ v : Lp H 2 μ, HasL2DirectionalDerivative w u v ∧ ‖v‖ ≤ R := by
  let h (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hp (n : ℕ) : 0 < h n := by dsimp [h]; positivity
  have hh : Tendsto h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall hp⟩
  let q (n : ℕ) : Lp H 2 μ := (h n)⁻¹ • (Lp.translateL2 u (h n • w) - u)
  have hq (n : ℕ) : ‖q n‖ ≤ R := by
    dsimp only [q]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hp n)]
    calc
      _ ≤ (h n)⁻¹ * (|h n| * R) := by gcongr; exact hR _
      _ = R := by rw [abs_of_pos (hp n), ← mul_assoc, inv_mul_cancel₀ (hp n).ne', one_mul]
  obtain ⟨σ, v, hσ, hlim, hv⟩ :=
    InnerProductSpace.exists_subseq_inner_tendsto_of_norm_le_over ℝ q hq
  refine ⟨v, ?_, hv⟩
  intro φ hφ hc
  let z : Lp H 2 μ := (hφ.continuous.memLp_of_hasCompactSupport hc).toLp φ
  have hz : z =ᵐ[μ] φ := MemLp.coeFn_toLp _
  have hs := ((test_pairing_hasDerivAt hφ hc u (-w) 0).tendsto_slope_zero_right.comp hh).comp
    hσ.tendsto_atTop
  have hs' : Tendsto (fun n => inner ℝ z (q (σ n))) atTop
      (𝓝 (-(∫ x, inner ℝ (fderiv ℝ φ x w) (u x) ∂μ))) := by
    have hzero : (∫ x, inner ℝ (φ x) (u x) ∂μ) = inner ℝ z u :=
      (test_inner_integral hφ.continuous hc u).symm
    simpa [Function.comp_def, q, translate_pairing hz, hzero, inner_sub_right,
      real_inner_smul_right, integral_neg, inner_neg_left, smul_eq_mul] using hs
  have hw : Tendsto (fun n => inner ℝ z (q (σ n))) atTop (𝓝 (inner ℝ z v)) := by
    simpa only [real_inner_comm z] using hlim z
  have hid := tendsto_nhds_unique hs' hw
  rw [test_inner_integral hφ.continuous hc v] at hid
  linarith

end MeasureTheory
