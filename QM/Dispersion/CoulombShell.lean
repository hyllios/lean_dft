/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import ForMathlib.Analysis.RadialLaplacian
import ForMathlib.Analysis.SphericalLaplacian

/-!
# Exterior Coulomb shell averages

## Main results

* `exterior_coulomb_shell` evaluates the normalized spherical average of the
  Coulomb kernel over a shell that excludes the origin.
* `neutral_direct_energy_zero` proves absolute integrability and exact cancellation
  for separated densities, including the localized 1s product in `hydrogen_direct_energy_zero`.
-/

namespace QM.Dispersion

open MeasureTheory Set Metric Filter ForMathlib
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

private theorem laplacian_invNorm (dim : Module.finrank ℝ E = 3) {x : E} (hx : x ≠ 0) :
    Laplacian.laplacian (fun y : E => ‖y‖⁻¹) x = 0 := by
  have hn := norm_ne_zero_iff.mpr hx
  rw [laplacian_comp_norm (φ := fun t : ℝ => t⁻¹) hx (by fun_prop (disch := assumption)),
    deriv_inv', deriv.fun_neg, deriv_fun_inv'' (c := fun t : ℝ => t ^ 2) (by fun_prop) (pow_ne_zero 2 hn), deriv_pow_field, dim]
  push_cast
  field_simp
  ring

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- Newton's exterior shell identity for normalized surface measure in three dimensions. -/
theorem exterior_coulomb_shell (dim : Module.finrank ℝ E = 3) (z : E) {r : ℝ}
    (hr : 0 ≤ r) (hz : r < ‖z‖) :
    sphericalAvg (fun x : E => ‖x‖⁻¹) z r = ‖z‖⁻¹ := by
  rcases hr.eq_or_lt with rfl | hr
  · simp
  let f := fun y : E => ‖y‖⁻¹
  let A := sphericalAvg f z
  let U := Ioo 0 ‖z‖
  have hnon (x : E) (hx : x ∈ ball z ‖z‖) : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hc : ContDiffOn ℝ 2 f (ball z ‖z‖) := fun x hx =>
    ((contDiffAt_norm ℝ (hnon x hx)).inv (norm_ne_zero_iff.mpr (hnon x hx))).contDiffWithinAt
  have hp := hc.mono (sdiff_subset (s := ball z ‖z‖) (t := {z}))
  have hz0 : 0 < ‖z‖ := hr.trans hz
  have hzc : z ∈ ball z ‖z‖ := mem_ball_self hz0
  have hnear : ∀ᶠ x in 𝓝[≠] z, x ∈ ball z ‖z‖ := nhdsWithin_le_nhds (isOpen_ball.mem_nhds hzc)
  have hA0 : ContinuousWithinAt A (Ici 0) 0 :=
    (hasDerivWithinAt_sphericalAvg_zero ((hc.contDiffAt (isOpen_ball.mem_nhds hzc)).differentiableAt (by simp))
      (Filter.Eventually.mono hnear fun x hx =>
        hc.continuousOn.continuousAt (isOpen_ball.mem_nhds hx))).continuousWithinAt
  have dA {s : ℝ} (hs : s ∈ U) : HasDerivAt A (deriv A s) s :=
    (hasDerivAt_sphericalAvg hp hs).differentiableAt.hasDerivAt
  have ddA {s : ℝ} (hs : s ∈ U) : HasDerivAt (deriv A) (deriv (deriv A) s) s :=
    (hasDerivAt_deriv_sphericalAvg hp hs).differentiableAt.hasDerivAt
  have ode {s : ℝ} (hs : s ∈ U) : deriv (deriv A) s * s + 2 * deriv A s = 0 := by
    have h := sphericalAvg_laplacian hp hs
    have hav : sphericalAvg (Laplacian.laplacian f) z s = 0 := by
      unfold sphericalAvg
      apply integral_eq_zero_of_ae
      filter_upwards with ω
      exact laplacian_invNorm dim (hnon _ (add_smul_mem_punctured hs ω).1)
    rw [hav, dim] at h
    change 0 = deriv (deriv A) s + (((3 : ℕ) : ℝ) - 1) / s * deriv A s at h
    field_simp [hs.1.ne'] at h
    norm_num at h
    linarith
  let slope := fun s => A s + s * deriv A s
  have ds {s : ℝ} (hs : s ∈ U) : HasDerivAt slope 0 s := by
    apply ((dA hs).fun_add ((hasDerivAt_id s).fun_mul (ddA hs))).congr_deriv
    dsimp; linarith [ode hs]
  obtain ⟨k, hk⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs => (ds hs).differentiableAt.differentiableWithinAt) (fun s hs => (ds hs).deriv)
  have heq {u : ℝ} (hu : u ∈ U) : A u = k := by
    let g := fun t => t * A t
    have hcont : ContinuousOn g (Icc 0 u) := by
      intro t ht
      rcases ht.1.eq_or_lt with rfl | ht0
      · exact continuousWithinAt_id.mul (hA0.mono (fun _ h => h.1))
      · exact continuousWithinAt_id.mul (dA ⟨ht0, ht.2.trans_lt hu.2⟩).continuousAt.continuousWithinAt
    have dg {t : ℝ} (ht : t ∈ Ioo 0 u) : HasDerivAt g k t := by
      have hU : t ∈ U := ⟨ht.1, ht.2.trans hu.2⟩
      apply ((hasDerivAt_id t).fun_mul (dA hU)).congr_deriv
      simpa [slope] using hk t hU
    obtain ⟨c, hc', he⟩ := exists_hasDerivAt_eq_slope g (fun _ => k) hu.1 hcont
      (fun t ht => dg ht)
    simp [g] at he
    field_simp [hu.1.ne'] at he
    nlinarith
  have ht : ∀ᶠ u in 𝓝[>] (0 : ℝ), A u = k := by
    filter_upwards [Ioo_mem_nhdsGT hz0] with u hu using heq hu
  have hev : A =ᶠ[𝓝[>] (0 : ℝ)] (fun _ => k) := ht
  have hlim := tendsto_nhds_unique (hA0.mono (Ioi_subset_Ici_self)).tendsto
    (tendsto_const_nhds.congr' hev.symm)
  exact (heq ⟨hr, hz⟩).trans (by simpa [A, f] using hlim.symm)

/-- The neutral direct interaction vanishes after averaging over the second
electron's shell, pointwise in the position of the first electron. -/
theorem neutral_coulomb_shell_cancel (dim : Module.finrank ℝ E = 3) (z x : E) {s : ℝ}
    (hs : 0 ≤ s) (hsep : ‖x‖ + s < ‖z‖) :
    (∫ ω : sphere (0 : E) 1, ‖z‖⁻¹ + ‖z - x + s • (ω : E)‖⁻¹ -
      ‖z - x‖⁻¹ - ‖z + s • (ω : E)‖⁻¹ ∂sphereMeasure E) = 0 := by
  have hz : s < ‖z‖ := by linarith [norm_nonneg x]
  have hx : s < ‖z - x‖ := by linarith [norm_sub_norm_le z x]
  have term (p : E) (hp : s < ‖p‖) :
      Integrable (fun ω : sphere (0 : E) 1 => ‖p + s • (ω : E)‖⁻¹) (sphereMeasure E) := by
    apply Integrable.of_integral_ne_zero
    exact (exterior_coulomb_shell dim p hs hp).trans_ne (inv_ne_zero (hs.trans_lt hp).ne')
  have hadd : Integrable (fun ω : sphere (0 : E) 1 => ‖z‖⁻¹ + ‖z - x + s • (ω : E)‖⁻¹)
      (sphereMeasure E) := (integrable_const _).add (term _ hx)
  have hsub : Integrable (fun ω : sphere (0 : E) 1 => ‖z‖⁻¹ + ‖z - x + s • (ω : E)‖⁻¹ - ‖z - x‖⁻¹)
      (sphereMeasure E) := hadd.sub (integrable_const _)
  rw [integral_sub hsub (term _ hz), integral_sub hadd (integrable_const (‖z - x‖⁻¹)),
    integral_add (integrable_const (‖z‖⁻¹)) (term _ hx)]
  simp only [integral_const, probReal_univ, one_smul]
  change ‖z‖⁻¹ + sphericalAvg (fun y : E => ‖y‖⁻¹) (z - x) s - ‖z - x‖⁻¹ - sphericalAvg (fun y : E => ‖y‖⁻¹) z s = 0
  rw [exterior_coulomb_shell dim _ hs hx, exterior_coulomb_shell dim _ hs hz]
  ring

private theorem integral_zero_of_shells {F : E → ℝ} (hF : Integrable F)
    (h : ∀ s : ℝ, 0 < s → sphericalAvg F 0 s = 0) : ∫ y, F y = 0 := by
  let μ : Measure E := volume
  let e := homeomorphUnitSphereProd E
  let G := fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) => F ((e.symm p).val)
  have hcomp : G ∘ e = F ∘ Subtype.val := funext fun y => by simp [G]
  have hi := (integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0 : E)).compl).mp hF.integrableOn
  have hp := μ.measurePreserving_homeomorphUnitSphereProd
  have hG := (hp.integrable_comp_emb (Homeomorph.measurableEmbedding _) (g := G)).mp (hcomp ▸ hi)
  have he := hp.integral_comp (Homeomorph.measurableEmbedding _) G
  change (∫ y, (G ∘ e) y ∂μ.comap Subtype.val) = _ at he
  rw [hcomp] at he
  change (∫ y : ({0}ᶜ : Set E), F y.val ∂μ.comap Subtype.val) = _ at he
  rw [integral_subtype_comap (measurableSet_singleton _).compl F, restrict_compl_singleton] at he
  rw [show (∫ y, F y) = _ from he, integral_prod_symm G hG]
  apply integral_eq_zero_of_ae
  filter_upwards with s
  have hz := h s.val s.property
  simp only [sphericalAvg, sphereMeasure, zero_add, integral_smul_measure, smul_eq_mul] at hz
  have hmass : (μ.toSphere univ)⁻¹.toReal ≠ 0 := by
    rw [ENNReal.toReal_inv]
    exact inv_ne_zero (ENNReal.toReal_ne_zero.mpr
      ⟨Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _), measure_ne_top _ _⟩)
  simpa [G, e, homeomorphUnitSphereProd_symm_apply_coe] using (mul_eq_zero.mp hz).resolve_left hmass

/-- Integrating against a radial electron density supported strictly inside the
neutral separation gives zero direct Coulomb interaction. -/
theorem neutral_coulomb_radial_cancel (dim : Module.finrank ℝ E = 3) (z x : E)
    (w : ℝ → ℝ) (hw : ∀ s, ‖z‖ ≤ ‖x‖ + s → w s = 0)
    (hi : Integrable (fun y : E => w ‖y‖ * (‖z‖⁻¹ + ‖z - x + y‖⁻¹ - ‖z - x‖⁻¹ - ‖z + y‖⁻¹))) :
    (∫ y : E, w ‖y‖ * (‖z‖⁻¹ + ‖z - x + y‖⁻¹ - ‖z - x‖⁻¹ - ‖z + y‖⁻¹)) = 0 := by
  apply integral_zero_of_shells hi
  intro s hs
  simp only [sphericalAvg, zero_add, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere,
    mul_one, abs_of_pos hs, integral_const_mul]
  rcases lt_or_ge (‖x‖ + s) ‖z‖ with h | h
  · rw [neutral_coulomb_shell_cancel dim z x hs.le h, mul_zero]
  · rw [hw s h, zero_mul]

/-- The neutral interaction between two integrable, disjointly localized
electron clouds. Only the second cloud needs to be radial. -/
theorem neutral_direct_energy_zero (dim : Module.finrank ℝ E = 3) (z : E)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hsep : a + b < ‖z‖)
    {ρ : E → ℝ} {w : ℝ → ℝ} (hρ : Integrable ρ) (hw : Integrable (fun y : E => w ‖y‖))
    (hρsupp : ∀ x, a < ‖x‖ → ρ x = 0) (hwsupp : ∀ t, b < t → w t = 0) :
    let F := fun p : E × E => ρ p.1 * w ‖p.2‖ *
      (‖z‖⁻¹ + ‖z - p.1 + p.2‖⁻¹ - ‖z - p.1‖⁻¹ - ‖z + p.2‖⁻¹)
    Integrable F (volume.prod volume) ∧ (∫ p, F p ∂volume.prod volume) = 0 := by
  let V := fun x y : E => ‖z‖⁻¹ + ‖z - x + y‖⁻¹ - ‖z - x‖⁻¹ - ‖z + y‖⁻¹
  let F := fun p : E × E => ρ p.1 * w ‖p.2‖ * V p.1 p.2
  change Integrable F _ ∧ (∫ p, F p ∂volume.prod volume) = 0
  let d := ‖z‖ - (a + b)
  have hd : 0 < d := sub_pos.mpr hsep
  have bound {x y : E} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) : |V x y| ≤ 4 * d⁻¹ := by
    have hz : d ≤ ‖z‖ := by dsimp [d]; linarith
    have hx' : d ≤ ‖z - x‖ := by dsimp [d]; linarith [norm_sub_norm_le z x]
    have tri (p : E) : ‖p‖ - ‖y‖ ≤ ‖p + y‖ := by simpa using norm_sub_norm_le p (-y)
    have hy' : d ≤ ‖z + y‖ := by dsimp [d]; linarith [tri z]
    have hxy : d ≤ ‖z - x + y‖ := by dsimp [d]; linarith [tri (z - x), norm_sub_norm_le z x]
    have hinv (u : E) (hu : d ≤ ‖u‖) : |‖u‖⁻¹| ≤ d⁻¹ := by
      rw [abs_of_nonneg (by positivity : 0 ≤ ‖u‖⁻¹)]
      exact inv_anti₀ hd hu
    have h₁ := abs_add_le (‖z‖⁻¹) (‖z - x + y‖⁻¹)
    have h₂ := abs_sub (‖z‖⁻¹ + ‖z - x + y‖⁻¹) (‖z - x‖⁻¹)
    have h₃ := abs_sub (‖z‖⁻¹ + ‖z - x + y‖⁻¹ - ‖z - x‖⁻¹) (‖z + y‖⁻¹)
    dsimp [V]
    linarith [hinv _ hz, hinv _ hx', hinv _ hy', hinv _ hxy]
  have hmeas : Measurable (fun p : E × E => V p.1 p.2) := by dsimp [V]; fun_prop
  have hi : Integrable F (volume.prod volume) := by
    apply ((hρ.norm.mul_prod hw.norm).mul_const (4 * d⁻¹)).mono'
      ((hρ.mul_prod hw).aestronglyMeasurable.mul hmeas.aestronglyMeasurable)
    filter_upwards with p
    rcases p with ⟨x, y⟩
    change ‖ρ x * w ‖y‖ * V x y‖ ≤ ‖ρ x‖ * ‖w ‖y‖‖ * (4 * d⁻¹)
    rw [norm_mul, norm_mul]
    by_cases hx : a < ‖x‖
    · simp [hρsupp x hx]
    by_cases hy : b < ‖y‖
    · simp [hwsupp _ hy]
    exact mul_le_mul_of_nonneg_left (bound (le_of_not_gt hx) (le_of_not_gt hy)) (by positivity)
  refine ⟨hi, ?_⟩
  rw [integral_prod F hi]
  apply integral_eq_zero_of_ae
  filter_upwards [hi.prod_right_ae] with x hxi
  by_cases hx : a < ‖x‖
  · simp [F, hρsupp x hx]
  have h : ∀ s, ‖z‖ ≤ ‖x‖ + s → ρ x * w s = 0 := by
    intro s hs
    rw [hwsupp _ (by linarith), mul_zero]
  exact neutral_coulomb_radial_cancel dim z x (fun s => ρ x * w s) h hxi

/-- The diagonal interatomic energy of the product of two hydrogen 1s
orbitals, each multiplied by the radial cutoff χ, vanishes exactly. -/
theorem hydrogen_direct_energy_zero (dim : Module.finrank ℝ E = 3) (z : E) (hz : z ≠ 0)
    (χ : ℝ → ℝ) (hc : Continuous χ) (hcut : ∀ t, ‖z‖ / 4 < t → χ t = 0) :
    let w := fun t => χ t ^ 2 * Real.exp (-2 * t) / Real.pi
    let F := fun p : E × E => w ‖p.1‖ * w ‖p.2‖ *
      (‖z‖⁻¹ + ‖z - p.1 + p.2‖⁻¹ - ‖z - p.1‖⁻¹ - ‖z + p.2‖⁻¹)
    Integrable F (volume.prod volume) ∧ (∫ p, F p ∂volume.prod volume) = 0 := by
  let w := fun t => χ t ^ 2 * Real.exp (-2 * t) / Real.pi
  have hw (t : ℝ) (ht : ‖z‖ / 4 < t) : w t = 0 := by simp [w, hcut t ht]
  have hi : Integrable (fun y : E => w ‖y‖) := by
    refine Continuous.integrable_of_hasCompactSupport (by dsimp [w]; fun_prop) ?_
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (‖z‖ / 4))
    intro y hy
    rw [mem_closedBall, dist_zero_right]
    exact le_of_not_gt (fun h => hy (hw _ h))
  have hr : 0 ≤ ‖z‖ / 4 := by positivity
  exact neutral_direct_energy_zero dim z hr hr (by linarith [norm_pos_iff.mpr hz])
    hi hi (fun x => hw ‖x‖) hw

end QM.Dispersion
