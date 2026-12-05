/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.GroundState.DualForm
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Periodic Sobolev regularity from translation estimates

## Main results

* `periodic_rep_of_increments` recovers an absolutely continuous representative and
  its sharp kinetic bound by weak compactness of the difference quotients.
-/

noncomputable section

namespace DFT.Continuum.Torus.GroundState

open MeasureTheory Set SturmLiouville Filter Topology DFT.Continuum.Line.GroundState

lemma circle_volume : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
  simpa using AddCircle.volume_eq_smul_haarAddCircle (T := 1)

lemma period_cover : MeasurePreserving ((↑) : ℝ → UnitAddCircle) vol01 AddCircle.haarAddCircle := by
  change MeasurePreserving _ (volume.restrict (Ioo (0 : ℝ) 1)) _
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← circle_volume]
  simpa using UnitAddCircle.measurePreserving_mk 0

lemma integral_period_cover {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : UnitAddCircle → E) :
    (∫ x, f x ∂AddCircle.haarAddCircle) = ∫ t, f (t : UnitAddCircle) ∂vol01 := by
  change _ = ∫ t in Ioo (0 : ℝ) 1, f (t : UnitAddCircle)
  rw [← circle_volume, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  simpa using (UnitAddCircle.integral_preimage 0 f).symm

/-- Bounded difference quotients on the circle give a periodic real Sobolev representative.
The coefficient of the squared displacement is retained in the kinetic estimate. -/
theorem periodic_rep_of_increments {u : UnitAddCircle → ℝ} (hu : MemLp u 2 AddCircle.haarAddCircle)
    {T : ℝ} (hT : 0 ≤ T) (hb : ∀ h : ℝ,
      (∫ x, (u (x + (h : UnitAddCircle)) - u x) ^ 2 ∂AddCircle.haarAddCircle) ≤ h ^ 2 * T) :
    ∃ g : ℝ → ℝ, H1N g ∧ g 1 = g 0 ∧ g =ᵐ[vol01] (fun t => u (t : UnitAddCircle)) ∧
      kinM g ≤ T := by
  let f (t : ℝ) := u (t : UnitAddCircle)
  have per : Function.Periodic f 1 := fun t => by simp [f]
  have hf : MemLp f 2 vol01 := hu.comp_measurePreserving period_cover
  have hi := per.intervalIntegrable₀ one_ne_zero
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 (hf.integrable one_le_two))
  let P (x : ℝ) := ∫ t in (0 : ℝ)..x, f t
  have delta (x y : ℝ) : (∫ t in x..y, f t) = P y - P x := by
    have := intervalIntegral.integral_add_adjacent_intervals (hi 0 x) (hi x y)
    dsimp [P]; linarith
  -- The increment estimate bounds the difference quotients in L².
  let r (k : ℕ) := 1 / ((k : ℝ) + 1)
  have hr (k : ℕ) : 0 < r k := by dsimp [r]; positivity
  let avg (k : ℕ) (x : ℝ) := (r k)⁻¹ * (P (x + r k) - P x)
  let diff (k : ℕ) (x : ℝ) := (r k)⁻¹ * (f (x + r k) - f x)
  have hd (k : ℕ) : MemLp (diff k) 2 vol01 := by
    have hh := (hu.comp_measurePreserving
      (measurePreserving_add_right AddCircle.haarAddCircle (r k : UnitAddCircle))).sub hu
    simpa [diff, f, Function.comp_def] using
      (hh.comp_measurePreserving period_cover).const_mul (r k)⁻¹
  let d (k : ℕ) := (hd k).toLp (diff k)
  have hn (k : ℕ) : ‖d k‖ ≤ √T := by
    apply Real.le_sqrt_of_sq_le
    rw [norm_sq_L2I, integral_congr_ae (((hd k).coeFn_toLp).mono fun _ e =>
      congrArg (fun z : ℝ => z ^ 2) e)]
    have hk := hb (r k)
    rw [integral_period_cover] at hk
    simp only [diff, mul_pow, integral_const_mul]
    have h := mul_le_mul_of_nonneg_left hk (sq_nonneg (r k)⁻¹)
    simpa [f, ← mul_assoc, ← mul_pow, (hr k).ne'] using h
  -- Their primitives are differences of local averages of the original function.
  have prim_eq (k : ℕ) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      prim (d k) x = avg k x - avg k 0 := by
    rw [prim, integral_congr_mu1 (hd k).coeFn_toLp hx]
    simp only [diff, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_sub _ (hi 0 x), intervalIntegral.integral_comp_add_right,
      delta, delta]
    · dsimp [avg]; ring
    · simpa using (hi (0 + r k) (x + r k)).comp_add_right (r k)
  obtain ⟨G, φ, hφ, hw⟩ := exists_weak_subseq hn
  have hp (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      Tendsto (fun k => prim (d (φ k)) x) atTop (𝓝 (prim G x)) :=
    ((continuous_eval_const (⟨x, hx⟩ : Icc (0 : ℝ) 1)).tendsto _).comp
      (tendsto_primP (fun k => hn (φ k)) hw)
  have hz : prim G 1 = 0 := by
    have hzero (k : ℕ) : prim (d k) 1 = 0 := by
      rw [prim_eq k 1 (by simp)]
      have e := per.intervalIntegral_add_eq (r k) 0
      rw [delta, delta] at e
      dsimp [avg]; simp only [zero_add] at e ⊢
      rw [add_comm 1, sub_eq_zero]; congr 1; linarith
    have h := hp 1 (by simp)
    symm; simpa only [hzero, tendsto_const_nhds_iff] using h
  have rlim : Tendsto r atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun k => (hr k).ne'⟩
  have ha : ∀ᵐ x ∂vol01, Tendsto (fun k => avg (φ k) x) atTop (𝓝 (f x)) := by
    filter_upwards [ae_restrict_of_ae (hi 0 1).ae_hasDerivAt_integral,
      ae_restrict_mem measurableSet_Ioo] with x hx hI
    have h := hx (by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hI) 0 (by simp)
    exact h.tendsto_slope_zero.comp (rlim.comp hφ.tendsto_atTop)
  -- Fix one Lebesgue point to recover the additive constant of the limiting primitive.
  obtain ⟨b, hbI, hbl⟩ := ((ae_restrict_mem measurableSet_Ioo).and ha).exists
  have hb' := Ioo_subset_Icc_self hbI
  let e : H1E := WithLp.toLp 2 (f b - prim G b, G)
  refine ⟨fnE e, h1N_fnE e, ?_, ?_, ?_⟩
  · change _ + prim G 1 = _ + prim G 0
    rw [hz]; simp [prim]
  · filter_upwards [ha, ae_restrict_mem measurableSet_Ioo] with x hx hI
    have h := (hp x (Ioo_subset_Icc_self hI)).sub (hp b hb')
    have h' : Tendsto (fun k => prim (d (φ k)) x - prim (d (φ k)) b) atTop
        (𝓝 (f x - f b)) := by
      simpa only [prim_eq _ _ (Ioo_subset_Icc_self hI), prim_eq _ _ hb', sub_sub_sub_cancel_right]
        using hx.sub hbl
    have := tendsto_nhds_unique h h'
    change f b - prim G b + prim G x = f x
    linarith
  · rw [kinM_fnE]
    change ‖G‖ ^ 2 ≤ T
    have h := le_of_tendsto' (hw G) fun k =>
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hn (φ k)) (norm_nonneg G))
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [Real.sq_sqrt hT, norm_nonneg G, Real.sqrt_nonneg T, sq_nonneg (‖G‖ - √T)]

end DFT.Continuum.Torus.GroundState
