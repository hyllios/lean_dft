/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.CorrelatedAtomic
import ForMathlib.Analysis.Sobolev.CompactLipschitz

/-!
# Spatial form estimates for the localized hydrogen dipole orbital

The orbital is a smooth function of the two electron positions and their
radii when the radii are treated as independent variables. Substituting
the norms preserves Lipschitz regularity at both Coulomb cusps.

## Main results

* `localizedDipoleOrbital_sobolev` proves square integrability of the orbital and its differential.
* `localizedDipoleOrbital_weak_derivative` identifies its spatial weak derivatives.
* `integrable_dipole_atomic_diagonal` proves absolute integrability of the shifted atomic energy density.
-/

namespace QM.Dispersion

open MeasureTheory HydrogenPair Set Real Metric Filter
open scoped Topology RealInnerProductSpace
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "X" => (E × E)

local instance : (volume : Measure X).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _

private noncomputable def coords (p : X) : X × (ℝ × ℝ) := (p, ‖p.1‖, ‖p.2‖)

private noncomputable def lifted (n : E) (P : Poly) (w : X × (ℝ × ℝ)) : ℝ :=
  (P.map fun a => (4 * a.coeff / denominator : ℝ) * (2 * w.2.1) ^ (a.left - 1) *
    (2 * w.2.2) ^ (a.right - 1) * hydrogenDipole n w.1.1 w.1.2).sum

private lemma smooth_lift (n : E) (P : Poly) : ContDiff ℝ 1 (lifted n P) := by
  induction P with
  | nil => exact contDiff_const
  | cons a P ih =>
    change ContDiff ℝ 1 (fun w => _ + lifted n P w)
    apply ContDiff.add _ ih
    dsimp only [hydrogenDipole]
    have hx : ContDiff ℝ 1 (fun w : X × (ℝ × ℝ) => w.1.1) := contDiff_fst.comp contDiff_fst
    have hy : ContDiff ℝ 1 (fun w : X × (ℝ × ℝ) => w.1.2) := contDiff_snd.comp contDiff_fst
    apply ContDiff.mul
    · fun_prop
    · exact (hx.inner ℝ hy).sub ((contDiff_const.mul (contDiff_const.inner ℝ hx)).mul
        (contDiff_const.inner ℝ hy))

private lemma local_regularity (R : ℝ) (n : E) (P : Poly) :
    LocallyLipschitz (fun p : X => hydrogenProduct R p.1 p.2 * relativeDipoleTrial n P p) := by
  let F := fun w : X × (ℝ × ℝ) =>
    (exp (-w.2.1) * hydrogenCutoff R w.2.1 * (exp (-w.2.2) * hydrogenCutoff R w.2.2) / π) *
    lifted n P w
  have hF : ContDiff ℝ 1 F := by
    have := contDiff_hydrogenCutoff R
    have := smooth_lift n P
    dsimp [F]; fun_prop
  have hn : LipschitzWith 1 (norm : E → ℝ) := lipschitzWith_one_norm
  have hc : LipschitzWith 1 coords := by
    unfold coords
    simpa only [one_mul, max_self, Function.comp_def, id_eq] using
      (LipschitzWith.id (α := X)).prodMk
        ((hn.comp (LipschitzWith.prod_fst (β := E))).prodMk
         (hn.comp LipschitzWith.prod_snd))
  have he : (fun p : X => hydrogenProduct R p.1 p.2 * relativeDipoleTrial n P p) = F ∘ coords := by
    funext p
    rfl
  rw [he]
  exact hF.locallyLipschitz.comp hc.locallyLipschitz

private lemma orbital_zero {R : ℝ} (hR : 0 < R) (n : E) (p : X) (h : R / 4 < ‖p‖) :
    Function.uncurry (localizedDipoleOrbital R n) p = 0 := by
  rw [Prod.norm_def, lt_max_iff] at h
  rcases h with hx | hy
  · simp [Function.uncurry, localizedDipoleOrbital, hydrogenProduct, localizedSlater,
      hydrogenCutoff_zero hR hx.le]
  · simp [Function.uncurry, localizedDipoleOrbital, hydrogenProduct, localizedSlater,
      hydrogenCutoff_zero hR hy.le]

/-- Support of the correction stays in the two nuclear localization balls. -/
theorem localizedDipoleOrbital_compact {R : ℝ} (hR : 0 < R) (n : E) :
    HasCompactSupport (Function.uncurry (localizedDipoleOrbital R n)) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : X) (R / 4))
  intro p hp
  exact orbital_zero hR n p (by simpa [mem_closedBall, dist_zero_right] using hp)

/-- Global spatial Lipschitz regularity, including the two electron-nucleus coincidence sets. -/
theorem localizedDipoleOrbital_lipschitz {R : ℝ} (hR : 0 < R) (n : E) :
    ∃ K, LipschitzWith K (Function.uncurry (localizedDipoleOrbital R n)) := by
  let f := Function.uncurry (localizedDipoleOrbital R n)
  have hc : LocallyLipschitz f := local_regularity R n trial
  exact hc.exists_lipschitzWith_of_hasCompactSupport (localizedDipoleOrbital_compact hR n)

/-- Weak spatial derivative in every direction, tested against compactly supported C¹ functions. -/
theorem localizedDipoleOrbital_weak_derivative {R : ℝ} (hR : 0 < R) (n : E)
    (φ : X → ℝ) (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ) (v : X) :
    (∫ p, fderiv ℝ (Function.uncurry (localizedDipoleOrbital R n)) p v * φ p) =
      -(∫ p, Function.uncurry (localizedDipoleOrbital R n) p * fderiv ℝ φ p v) := by
  obtain ⟨K, hK⟩ := localizedDipoleOrbital_lipschitz hR n
  obtain ⟨D, hD⟩ := hφ.lipschitzWith_of_hasCompactSupport hcφ (by simp)
  have hi := LipschitzWith.integral_lineDeriv_mul_eq (μ := (volume : Measure X)) hK hD hcφ v
  calc _ = ∫ p, lineDeriv ℝ (Function.uncurry (localizedDipoleOrbital R n)) p v * φ p := by
              apply integral_congr_ae
              filter_upwards [hK.ae_differentiableAt (μ := (volume : Measure X))] with p hp
              rw [hp.lineDeriv_eq_fderiv]
       _ = _ := by
              rw [hi, ← integral_neg]
              apply integral_congr_ae
              filter_upwards with p
              rw [((hφ.differentiable (by simp)) p).lineDeriv_eq_fderiv, map_neg]
              ring

/-- The spatial orbital and its full weak differential are square integrable. -/
theorem localizedDipoleOrbital_sobolev {R : ℝ} (hR : 0 < R) (n : E) :
    Integrable (fun p => (Function.uncurry (localizedDipoleOrbital R n) p) ^ 2) ∧
    Integrable (fun p => ‖fderiv ℝ (Function.uncurry (localizedDipoleOrbital R n)) p‖ ^ 2) := by
  let f := Function.uncurry (localizedDipoleOrbital R n)
  obtain ⟨K, hK⟩ := localizedDipoleOrbital_lipschitz hR n
  have hc : HasCompactSupport f := localizedDipoleOrbital_compact hR n
  constructor
  · exact (hK.continuous.pow 2).integrable_of_hasCompactSupport (by simpa only [sq] using hc.mul_left (f := f))
  let s := tsupport (fderiv ℝ f)
  have hs : IsCompact s := hc.fderiv ℝ
  have hi : Integrable (s.indicator (fun _ : X => (K : ℝ) ^ 2)) :=
    (integrable_indicator_iff hs.measurableSet).2 (integrableOn_const hs.measure_ne_top)
  apply hi.mono' ((measurable_fderiv ℝ f).norm.pow_const 2).aestronglyMeasurable
  filter_upwards with p
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  by_cases hp : p ∈ s
  · rw [indicator_of_mem hp]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hK) 2
  · rw [indicator_of_notMem hp, show fderiv ℝ f p = 0 from image_eq_zero_of_notMem_tsupport hp]
    simp

private lemma relative_axis (n : E) (P : Poly) (x : E) :
    relativeDipoleTrial n P (0,x) = 0 ∧ relativeDipoleTrial n P (x,0) = 0 := by
  induction P with
  | nil => simp [relativeDipoleTrial]
  | cons a P ih =>
    change _ + relativeDipoleTrial n P (0,x) = 0 ∧ _ + relativeDipoleTrial n P (x,0) = 0
    simp [ih, hydrogenDipole]

/-- Each singular nuclear potential is absolutely integrable against the squared
correction. Its dipole factor vanishes when either electron is at its nucleus. -/
theorem localizedDipoleOrbital_nuclear_terms {R : ℝ} (hR : 0 < R) (n : E) :
    Integrable (fun p : X => ‖p.1‖⁻¹ * (Function.uncurry (localizedDipoleOrbital R n) p) ^ 2) ∧
    Integrable (fun p : X => ‖p.2‖⁻¹ * (Function.uncurry (localizedDipoleOrbital R n) p) ^ 2) := by
  let f := Function.uncurry (localizedDipoleOrbital R n)
  obtain ⟨K, hK⟩ := localizedDipoleOrbital_lipschitz hR n
  have hcont : Continuous f := hK.continuous
  have hi : Integrable (fun p => (K : ℝ) * ‖f p‖) := (hcont.integrable_of_hasCompactSupport (localizedDipoleOrbital_compact hR n)).norm.const_mul (K : ℝ)
  have bound {r t : ℝ} (hr : 0 ≤ r) (ht : |t| ≤ (K : ℝ) * r) : ‖r⁻¹ * t ^ 2‖ ≤ (K : ℝ) * ‖t‖ := by
    rcases hr.eq_or_lt with h | h
    · simp [← h]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs, ← sq_abs t]
    rw [← div_eq_inv_mul, div_le_iff₀ h]
    nlinarith only [mul_le_mul_of_nonneg_left ht (abs_nonneg t)]
  have bx (p : X) : dist (f p) (f (0,p.2)) ≤ (K : ℝ) * dist p (0,p.2) := hK.dist_le_mul ..
  have by' (p : X) : dist (f p) (f (p.1,0)) ≤ (K : ℝ) * dist p (p.1,0) := hK.dist_le_mul ..
  have zx (x : E) : f (0,x) = 0 := by simp [f, localizedDipoleOrbital, (relative_axis n trial x).1]
  have zy (x : E) : f (x,0) = 0 := by simp [f, localizedDipoleOrbital, (relative_axis n trial x).2]
  constructor
  · apply hi.mono' ((measurable_fst.norm.inv.mul (hcont.measurable.pow_const 2)).aestronglyMeasurable)
    filter_upwards with p
    apply bound (norm_nonneg _)
    simpa [zx, Prod.dist_eq, dist_zero_right, Real.norm_eq_abs] using bx p
  · apply hi.mono' ((measurable_snd.norm.inv.mul (hcont.measurable.pow_const 2)).aestronglyMeasurable)
    filter_upwards with p
    apply bound (norm_nonneg _)
    simpa [show Function.uncurry (localizedDipoleOrbital R n) = f from rfl, zy, Prod.dist_eq,
      dist_zero_right, Real.norm_eq_abs] using by' p

/-- Both Cartesian partial-gradient terms used in the atomic energy density
are integrable in the physical product volume. -/
theorem localizedDipoleOrbital_gradients {R : ℝ} (hR : 0 < R) (n : E) :
    let V := localizedDipoleOrbital R n
    Integrable (fun p : X => ‖gradient (fun x => V x p.2) p.1‖ ^ 2) ∧
    Integrable (fun p : X => ‖gradient (V p.1) p.2‖ ^ 2) := by
  let f := Function.uncurry (localizedDipoleOrbital R n)
  obtain ⟨K, hK⟩ := localizedDipoleOrbital_lipschitz hR n
  have sliced (L : E →L[ℝ] X) (hL : ‖L‖ = 1) :
      Integrable (fun p => ‖(fderiv ℝ f p).comp L‖ ^ 2) := by
    have hm : Continuous (fun A : X →L[ℝ] ℝ => A.comp L) := continuous_id.clm_comp_const L
    apply (localizedDipoleOrbital_sobolev hR n).2.mono'
      (((hm.measurable.comp (measurable_fderiv ℝ f)).norm.pow_const 2).aestronglyMeasurable)
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa [hL] using (fderiv ℝ f p).opNorm_comp_le L
  constructor
  · apply (sliced _ (ContinuousLinearMap.norm_inl ℝ E E)).congr
    filter_upwards [hK.ae_differentiableAt (μ := (volume : Measure X))] with p hp
    have h := (hp.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2)).fderiv
    simpa only [f, Function.comp_def, Function.uncurry, gradient, LinearIsometryEquiv.norm_map] using congrArg (fun A : E →L[ℝ] ℝ => ‖A‖ ^ 2) h.symm
  · apply (sliced _ (ContinuousLinearMap.norm_inr ℝ E E)).congr
    filter_upwards [hK.ae_differentiableAt (μ := (volume : Measure X))] with p hp
    have h := (hp.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)).fderiv
    simpa only [f, Function.comp_def, Function.uncurry, gradient, LinearIsometryEquiv.norm_map] using congrArg (fun A : E →L[ℝ] ℝ => ‖A‖ ^ 2) h.symm

/-- Absolute integrability of the spatial shifted atomic diagonal for the localized correction. -/
theorem integrable_dipole_atomic_diagonal {R : ℝ} (hR : 0 < R) (n : E) :
    Integrable (shiftedAtomicMixedDensity (localizedDipoleOrbital R n) (localizedDipoleOrbital R n)) := by
  obtain ⟨hx, hy⟩ := localizedDipoleOrbital_gradients hR n
  obtain ⟨vx, vy⟩ := localizedDipoleOrbital_nuclear_terms hR n
  apply (((hx.add hy).div_const 2).add (((localizedDipoleOrbital_sobolev hR n).1.sub vx).sub vy)).congr
  filter_upwards with p
  simp only [shiftedAtomicMixedDensity, Pi.add_apply, Pi.sub_apply, Function.uncurry,
    real_inner_self_eq_norm_sq]
  ring

end QM.Dispersion
