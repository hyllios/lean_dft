/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.Torus.Grid.Orthogonal

/-! # Strong convergence of piecewise constant grid samples -/

open Filter Topology MeasureTheory ForMathlib UnitAddTorus Finset
open DFT.Continuum.Torus.GroundState QM.ManyBody.Torus.Ring
open scoped Real ComplexConjugate InnerProductSpace ENNReal

namespace DFT.Continuum.Torus.Grid
noncomputable section

variable {N n spin b : ℕ}

lemma mode_limit (k : Fin N → ℤ) :
    Tendsto (fun b ↦ mode b k) atTop (𝓝 (torusBasis k)) := by
  let f (b : ℕ) (x : UnitAddTorus (Fin N)) := ‖mFourier k (snap b x) - mFourier k x‖ ^ 2
  have he (b) : ‖mode b k - torusBasis k‖ ^ 2 = ∫ x, f b x ∂torusMeasure _ := by
    rw [torusBasis_apply, ← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (mode b k) ((mFourier k).toLp 2 (torusMeasure _) ℂ),
      mode_ae b k, (mFourier k).coeFn_toLp (p := 2) (𝕜 := ℂ) (torusMeasure _)]
      with x hs hc hx
    rw [real_inner_self_eq_norm_sq, hs, Pi.sub_apply, hc, hx]
  have hh : Tendsto (fun b ↦ ∫ x, f b x ∂torusMeasure _) atTop (𝓝 0) := by
    rw [← integral_zero (μ := torusMeasure (Fin N)) (G := ℝ)]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 4)
    · filter_upwards with b
      exact ((((mFourier k).continuous.measurable.comp
        (snap_meas b)).sub (mFourier k).continuous.measurable).norm.pow_const 2)
        |>.aestronglyMeasurable
    · filter_upwards with b
      filter_upwards with x
      unfold f
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h := norm_sub_le (mFourier k (snap b x)) (mFourier k x)
      rw [character_norm, character_norm] at h
      nlinarith [norm_nonneg (mFourier k (snap b x) - mFourier k x)]
    · exact integrable_const _
    filter_upwards with x
    simpa [f, Function.comp_def] using
      ((((mFourier k).continuous.tendsto x).comp (snap_limit x)).sub_const
        (mFourier k x)).norm.pow 2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, ← he, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hh

lemma box_limit (u : TorusL2 (Fin N)) (m : ℕ) :
    Tendsto (fun b ↦ sample b (boxWave u m)) atTop (𝓝 (boxWave u m)) := by
  have ht := tendsto_finsetSum (modes N m) fun k _ ↦
    (mode_limit k).const_smul (mFourierCoeff u k)
  have he : boxWave u m = ∑ k ∈ modes N m, mFourierCoeff u k • torusBasis k := by
    simp only [boxWave, boxPolynomial, map_sum, map_smul, torusBasis_apply]
  conv_rhs => rw [he]
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop m] with b hb
  have hsub : modes N m ⊆ modes N b := by
    apply Fintype.piFinset_subset
    intro i z hz
    simp only [mem_Icc] at hz ⊢
    omega
  unfold sample
  rw [← sum_subset hsub (f := fun k ↦ mFourierCoeff (boxWave u m) k • mode b k)
    (fun k _ hk ↦ by rw [coeff_boxWave, ite_eq_right hk, zero_smul])]
  exact sum_congr rfl fun k hk ↦ by rw [coeff_boxWave, ite_eq_left hk]

theorem sample_limit (u : TorusL2 (Fin N)) :
    Tendsto (fun b ↦ sample b u) atTop (𝓝 u) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hp : 0 < ε / 3 := by positivity
  obtain ⟨m, hm⟩ := (Metric.tendsto_nhds.mp (boxPolynomial_tendsto u) _ hp).exists
  filter_upwards [Metric.tendsto_nhds.mp (box_limit u m) _ hp] with b hb
  have hh : dist (sample b u) (sample b (boxWave u m)) ≤ dist (boxWave u m) u := by
    rw [dist_comm (boxWave u m), dist_eq_norm, dist_eq_norm, ← sample_sub]
    apply sample_le
  linarith [dist_triangle (sample b u) (sample b (boxWave u m)) u,
    dist_triangle (sample b (boxWave u m)) (boxWave u m) u]

theorem sample_congr {u : ℕ → TorusL2 (Fin N)} {v : TorusL2 (Fin N)}
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (hu : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun i ↦ sample (m i) (u i)) atTop (𝓝 v) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have h : Tendsto (fun i ↦ ‖u i - v‖ + ‖sample (m i) v - v‖) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hu).add
      (tendsto_iff_norm_sub_tendsto_zero.mp ((sample_limit v).comp hm))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun i ↦ norm_nonneg _)
    fun i ↦ (norm_sub_le_norm_sub_add_norm_sub _ (sample (m i) v) _).trans
      (add_le_add_left (by rw [← sample_sub]; apply sample_le) _)


end
end DFT.Continuum.Torus.Grid
