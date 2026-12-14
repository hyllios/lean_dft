/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import ForMathlib.Analysis.Sobolev.ContinuousWeakGrad
import ForMathlib.Analysis.LaplacianCalculus
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Interior minima for weak Laplacian inequalities

## Main results

* `exists_laplacian_contact` compares a continuous weak supersolution with a
  smooth barrier at a minimum inside a closed ball.
-/

namespace ForMathlib
noncomputable section
open MeasureTheory Set Filter Topology Metric InnerProductSpace
open scoped Convolution Laplacian ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma lap_min {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    {x : E} (hm : IsLocalMin f x) : 0 ≤ Δ f x := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  apply Finset.sum_nonneg
  intro i _
  let v := stdOrthonormalBasis ℝ E i
  let g (t : ℝ) := f (x + t • v)
  have hg : Differentiable ℝ g := (hf.differentiable (by simp)).comp
    (show Differentiable ℝ (fun t : ℝ => x + t • v) by fun_prop)
  have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x + t • v) by fun_prop).tendsto 0
  have hm' : IsLocalMin g 0 := by
    simpa [IsLocalMin, IsMinFilter, g] using ht.eventually hm
  rw [iteratedFDeriv_two_apply_eq_deriv_deriv v hf.contDiffAt]
  change 0 ≤ deriv (deriv g) 0
  by_contra! h
  have he := deriv_neg_right_of_sign_deriv (f := g) (nhdsWithin_le_nhds
    (eventually_nhdsWithin_sign_eq_of_deriv_neg h hm'.deriv_eq_zero))
  obtain ⟨b, hb, hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  have ha' : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Ioo 0 b := Ioo_mem_nhdsGT (show 0 < b from hb)
  have he' : ∀ᶠ a in 𝓝[>] (0 : ℝ), g 0 ≤ g a := nhdsWithin_le_nhds hm'
  obtain ⟨a, ha, hma⟩ := (ha'.and he').exists
  obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_slope g ha.1 hg.continuous.continuousOn hg.differentiableOn
  have hn : deriv g c < 0 := hd ⟨hc.1, hc.2.trans ha.2⟩
  rw [hdc] at hn
  exact hn.not_ge (div_nonneg (sub_nonneg.mpr hma) (sub_nonneg.mpr ha.1.le))

omit [FiniteDimensional ℝ E] in
private lemma reflect_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : Differentiable ℝ f) (x : E) :
    fderiv ℝ (fun y => f (x - y)) = fun y => -fderiv ℝ f (x - y) := by
  funext y
  have hs : HasFDerivAt (fun z : E => x - z) (-ContinuousLinearMap.id ℝ E) y := by
    simpa using (hasFDerivAt_id y).const_sub x
  exact ((hf _).hasFDerivAt.comp y hs).fderiv.trans (by ext; simp)

private lemma reflect_lap {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x y : E) :
    Δ (fun z => f (x - z)) y = Δ f (x - y) := by
  rw [laplacian_eq_sum_fderiv_fderiv, laplacian_eq_sum_fderiv_fderiv,
    reflect_deriv (hf.differentiable (by simp))]
  have hd₁ : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hd := hd₁.differentiable one_ne_zero
  have e : (fun z => -fderiv ℝ f (x - z)) = -(fun z => fderiv ℝ f (x - z)) := rfl
  rw [e, fderiv_neg, congrFun (reflect_deriv hd x) y]
  simp

local notation "M" => ContinuousLinearMap.lsmul ℝ ℝ

private def part (v : E) (f : E → ℝ) (x : E) := fderiv ℝ f x v

omit [FiniteDimensional ℝ E] in
private lemma part_compact {f : E → ℝ} (hc : HasCompactSupport f) (v : E) :
    HasCompactSupport (part v f) :=
  (hc.fderiv ℝ).comp_left (g := fun D : E →L[ℝ] ℝ => D v) rfl

omit [FiniteDimensional ℝ E] in
private lemma part_smooth {f : E → ℝ} (hf : ContDiff ℝ 2 f) (v : E) :
    ContDiff ℝ 1 (part v f) :=
  (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const

private lemma lap_parts {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    Δ f x = ∑ i, part (stdOrthonormalBasis ℝ E i) (part (stdOrthonormalBasis ℝ E i) f) x := by
  rw [laplacian_eq_sum_fderiv_fderiv]
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold part
  rw [fderiv_clm_apply (hd.differentiable one_ne_zero x) (differentiableAt_const _)]
  simp

variable [MeasurableSpace E] [BorelSpace E]

private lemma part_conv {u f : E → ℝ} (hu : Continuous u) (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (v : E) :
    part v (u ⋆[(M).flip, volume] f) = u ⋆[(M).flip, volume] part v f := by
  funext x
  rw [part, (hc.hasFDerivAt_convolution_right (M).flip hu.locallyIntegrable hf x).fderiv]
  exact convolution_precompR_apply (M).flip hu.locallyIntegrable (hc.fderiv ℝ)
    (hf.continuous_fderiv one_ne_zero) x v

private lemma lap_conv {u f : E → ℝ} (hu : Continuous u) (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) (x : E) :
    Δ (f ⋆[M, volume] u) x = ∫ y, Δ f (x - y) * u y := by
  have hd : ContDiff ℝ 2 (u ⋆[(M).flip, volume] f) :=
    hc.contDiff_convolution_right (n := 2) (M).flip hu.locallyIntegrable hf
  rw [← convolution_flip (M), lap_parts hd]
  simp_rw [lap_parts hf, Finset.sum_mul]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [part_conv hu (hf.of_le (by simp)) hc,
      part_conv hu (part_smooth hf _) (part_compact hc _), convolution_def]
    rfl
  · intro i _
    let v := stdOrthonormalBasis ℝ E i
    have hh : Continuous (part v (part v f)) :=
      ((part_smooth hf v).continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact (part_compact (part_compact hc v) v).convolutionExists_right
      (M).flip hu.locallyIntegrable hh x

private def smooth (u : E → ℝ) (k : ℕ) :=
  (molBump (E := E) k).normed volume ⋆[M, volume] u

private lemma smoothed_le {u v : E → ℝ} (hu : Continuous u)
    (hw : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      (∫ x, Δ f x * u x) ≤ ∫ x, f x * v x) (k : ℕ) (x : E) :
    Δ (smooth u k) x ≤ smooth v k x := by
  let ρ := (molBump (E := E) k).normed volume
  have hc : HasCompactSupport ρ := (molBump k).hasCompactSupport_normed
  have hd : ContDiff ℝ ∞ ρ := (molBump k).contDiff_normed
  have he : HasCompactSupport (fun y => ρ (x - y)) := by
    simpa [sub_eq_add_neg, Function.comp_def] using hc.comp_homeomorph (Homeomorph.subLeft x)
  have hh := hw _ (hd.comp (contDiff_const.sub contDiff_id)) he
    (fun y => (molBump k).nonneg_normed (x - y))
  have hd₂ : ContDiff ℝ 2 ρ := hd.of_le (by simp)
  change (∫ y, Δ (fun z => ρ (x - z)) y * u y) ≤ ∫ y, ρ (x - y) * v y at hh
  simp_rw [reflect_lap hd₂] at hh
  unfold smooth
  rw [lap_conv hu hd₂ hc, ← convolution_flip, convolution_def]
  exact hh

private lemma smooth_limit {u : E → ℝ} (hu : Continuous u)
    {p : ℕ → ℕ} (hp : Tendsto p atTop atTop)
    {x : ℕ → E} {a : E} (hx : Tendsto x atTop (𝓝 a)) :
    Tendsto (fun n => smooth u (p n) (x n)) atTop (𝓝 (u a)) := by
  have ht : TendstoLocallyUniformlyOn (fun n => smooth u (p n)) u atTop univ := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε y hy
    obtain ⟨s, hs, hs'⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp
      (tendstoLocallyUniformlyOn_molBump hu) ε hε y hy
    exact ⟨s, hs, hp.eventually hs'⟩
  exact ht.tendsto_comp hu.continuousWithinAt (mem_univ _) (by rwa [nhdsWithin_univ])

/-- If the difference from a smooth barrier has a value strictly below all boundary
values, it attains its minimum inside the ball where the Laplacian comparison holds. -/
theorem exists_laplacian_contact {u v b : E → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hw : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      (∫ x, Δ f x * u x) ≤ ∫ x, f x * v x)
    (hb : ContDiff ℝ 2 b) {c z : E} {r : ℝ} (hz : z ∈ ball c r)
    (hbd : ∀ x ∈ sphere c r, u z - b z < u x - b x) :
    ∃ x ∈ ball c r, IsLocalMin (u - b) x ∧ u x - b x ≤ u z - b z ∧ Δ b x ≤ v x := by
  have hc := isCompact_closedBall c r
  have hd (k : ℕ) : ContDiff ℝ 2 (smooth u k) := by
    have h := (molBump (E := E) k).hasCompactSupport_normed (μ := volume)
      |>.contDiff_convolution_left
      (μ := volume) (M) ((molBump k).contDiff_normed (n := (⊤ : ℕ∞))) hu.locallyIntegrable
    exact h.of_le (by simp)
  choose p hp hmin using fun k => hc.exists_isMinOn ⟨z, ball_subset_closedBall hz⟩
    ((hd k).continuous.sub hb.continuous).continuousOn
  obtain ⟨x, hx, q, hq, ht⟩ := hc.tendsto_subseq hp
  have hl := (smooth_limit hu hq.tendsto_atTop ht).sub ((hb.continuous.tendsto _).comp ht)
  have hmin' : IsMinOn (u - b) (closedBall c r) x := by
    intro w hw'
    apply le_of_tendsto_of_tendsto' hl
      ((smooth_limit hu hq.tendsto_atTop (tendsto_const_nhds (x := w))).sub_const (b w))
    exact fun n => hmin (q n) hw'
  have hlz : u x - b x ≤ u z - b z := hmin' (ball_subset_closedBall hz)
  have hi : x ∈ ball c r := mem_ball.mpr ((mem_closedBall.mp hx).lt_of_ne
    (fun h => hlz.not_gt (hbd x (mem_sphere.mpr h))))
  refine ⟨x, hi, hmin'.isLocalMin (closedBall_mem_nhds_of_mem hi), hlz, ?_⟩
  have hcb : Continuous (Δ b : E → ℝ) := by
    rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    exact continuous_finsetSum _ fun _ _ =>
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ _).continuous.comp
        (hb.continuous_iteratedFDeriv (m := 2) le_rfl)
  apply le_of_tendsto_of_tendsto ((hcb.tendsto _).comp ht) (smooth_limit hv hq.tendsto_atTop ht)
  filter_upwards [ht.eventually (isOpen_ball.mem_nhds hi)] with n hn
  have hm := (hmin (q n)).isLocalMin (closedBall_mem_nhds_of_mem hn)
  have h := lap_min ((hd (q n)).sub hb) hm
  change 0 ≤ Δ (smooth u (q n) - b) (p (q n)) at h
  rw [(hd (q n)).contDiffAt.laplacian_sub hb.contDiffAt] at h
  exact (sub_nonneg.mp h).trans (smoothed_le hu hw _ _)

end
end ForMathlib
