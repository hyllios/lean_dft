/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.CorrelatedTrialEnergy

/-!
# Exchange-symmetric hydrogen trial

In coordinates centered at different nuclei, exchanging the electrons also
translates their coordinates. The two localized orbitals have disjoint
supports. Symmetrizing doubles the norm squared and the quadratic form.

## Main results

* `singlet_trial_integrals` evaluates both integrals after exchange symmetrization.
* `tendsto_singlet_molecular_quotient` evaluates the normalized shifted energy.
-/

namespace QM.Dispersion

open MeasureTheory Set Real Filter
open scoped Topology RealInnerProductSpace
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "X" => (E × E)

/-- Exchange laboratory positions expressed relative to their respective nuclei. -/
noncomputable def exchangeElectrons (z : E) (p : X) : X := (p.2+z,p.1-z)

/-- The spatial singlet trial, before normalization. -/
noncomputable def singletOrbital (R : ℝ) (n : E) (p : X) : ℝ :=
  Function.uncurry (correlatedOrbital R n) p +
    Function.uncurry (correlatedOrbital R n) (exchangeElectrons (R • n) p)

/-- The spatial orbital is symmetric under exchange of the laboratory electron coordinates. -/
theorem singletOrbital_exchange (R : ℝ) (n : E) (p : X) :
    singletOrbital R n (exchangeElectrons (R • n) p) = singletOrbital R n p := by
  simp [singletOrbital,exchangeElectrons,add_comm]

private noncomputable def molecularDensity (R : ℝ) (n : E) (f : X → ℝ) (p : X) : ℝ :=
  shiftedAtomicMixedDensity (Function.curry f) (Function.curry f) p +
    interatomicCoulomb R n p * (f p)^2

/-- Shifted two-electron molecular energy density of the symmetric trial. -/
noncomputable def singletMolecularForm (R : ℝ) (n : E) : X → ℝ :=
  molecularDensity R n (singletOrbital R n)

private lemma exchange_equiv (z : E) : ∃ T : X ≃ₜ X, ⇑T = exchangeElectrons z ∧
    MeasurePreserving T (volume : Measure X) volume := by
  let T := (Homeomorph.prodComm E E).trans (Homeomorph.addRight (z,-z))
  refine ⟨T, ?_, ?_⟩
  · funext p; simp [T,exchangeElectrons, sub_eq_add_neg]; rfl
  · let : (volume : Measure X).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume volume
    exact (measurePreserving_add_right (volume : Measure X) (z,-z)).comp
      (Measure.measurePreserving_swap (μ := (volume : Measure E)) (ν := volume))

private lemma exchange_density (R : ℝ) (n : E) (f : X → ℝ) (p : X) :
    molecularDensity R n (f ∘ exchangeElectrons (R • n)) p =
      molecularDensity R n f (exchangeElectrons (R • n) p) := by
  let z := R • n
  let T := exchangeElectrons z
  have dx : gradient (fun x => f (T (x,p.2))) p.1 =
      gradient (fun y => f (p.2+z,y)) (p.1-z) := by
    unfold gradient
    exact congrArg _ (fderiv_comp_sub (𝕜 := ℝ) (f := fun y => f (p.2+z,y)) (x := p.1) z)
  have dy : gradient (fun y => f (T (p.1,y))) p.2 =
      gradient (fun x => f (x,p.1-z)) (p.2+z) := by
    unfold gradient
    exact congrArg _ (fderiv_comp_add_right (𝕜 := ℝ) (f := fun x => f (x,p.1-z)) (x := p.2) z)
  simp only [molecularDensity,shiftedAtomicMixedDensity,Function.curry,Function.comp_apply]
  change gradient (Function.curry (f ∘ exchangeElectrons (R • n)) p.1) p.2 = _ at dy
  change _ = gradient (Function.curry f (p.2+z)) (p.1-z) at dx
  rw [dx,dy]
  change _ + interatomicCoulomb R n p * f (T p)^2 = _
  simp only [interatomicCoulomb,exchangeElectrons, T, z]
  set Z := R • n
  rw [show Z + (p.1 - Z - (p.2 + Z)) = -(Z + (p.2 - p.1)) by abel,
      show Z - (p.2 + Z) = -p.2 by abel, show Z + (p.1-Z) = p.1 by abel,
      show p.1-Z = -(Z-p.1) by abel, norm_neg, norm_neg, norm_neg, add_comm p.2 Z]
  ring

private lemma density_germ (R : ℝ) (n : E) {f g : X → ℝ} {p : X} (h : f =ᶠ[𝓝 p] g) :
    molecularDensity R n f p = molecularDensity R n g p := by
  have tx : Tendsto (fun x : E => (x,p.2)) (𝓝 p.1) (𝓝 p) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have ty : Tendsto (fun y : E => (p.1,y)) (𝓝 p.2) (𝓝 p) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hx := h.comp_tendsto tx
  have hy := h.comp_tendsto ty
  change (fun x => f (x,p.2)) =ᶠ[𝓝 p.1] (fun x => g (x,p.2)) at hx
  change (fun y => f (p.1,y)) =ᶠ[𝓝 p.2] (fun y => g (p.1,y)) at hy
  have yy := hy.gradient_eq (𝕜 := ℝ)
  change gradient (Function.curry f p.1) p.2 = gradient (Function.curry g p.1) p.2 at yy
  simp only [molecularDensity,shiftedAtomicMixedDensity,Function.curry,hx.gradient_eq,yy,h.eq_of_nhds]

private lemma disjoint_germs {R : ℝ} (hR : 0 < R) {n : E} (hn : ‖n‖=1) (p : X) :
    let f := Function.uncurry (correlatedOrbital R n)
    (f =ᶠ[𝓝 p] 0) ∨ (f ∘ exchangeElectrons (R • n) =ᶠ[𝓝 p] 0) := by
  let z := R • n
  have hz : ‖z‖=R := by simp [z,norm_smul,abs_of_pos hR,hn]
  have sep : R ≤ ‖p.1‖ + ‖p.1-z‖ := by
    have hh := norm_sub_le p.1 (p.1-z)
    rwa [sub_sub_cancel,hz] at hh
  by_cases h : R/4 < ‖p.1‖
  · left
    filter_upwards [((continuous_fst.norm).continuousAt (x := p)).eventually (lt_mem_nhds h)] with q hq
    change correlatedOrbital R n q.1 q.2 = 0
    simp [correlatedOrbital,localizedDipoleOrbital,hydrogenProduct,localizedSlater,hydrogenCutoff_zero hR hq.le]
  · right
    have h' : R/4 < ‖p.1-z‖ := by linarith
    have hc : Continuous (fun q : X => ‖q.1-z‖) := by fun_prop
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h')] with q hq
    change correlatedOrbital R n (q.2+z) (q.1-z) = 0
    simp [correlatedOrbital,localizedDipoleOrbital,hydrogenProduct,localizedSlater,hydrogenCutoff_zero hR hq.le]

private lemma singlet_split {R : ℝ} (hR : 0 < R) {n : E} (hn : ‖n‖=1) (p : X) :
    let f := Function.uncurry (correlatedOrbital R n)
    let T := exchangeElectrons (R • n)
    (singletOrbital R n p)^2 = (f p)^2 + (f (T p))^2 ∧
      singletMolecularForm R n p = correlatedMolecularForm R n p + correlatedMolecularForm R n (T p) := by
  let f := Function.uncurry (correlatedOrbital R n)
  let g := f ∘ exchangeElectrons (R • n)
  have zeroD : molecularDensity R n (0 : X → ℝ) p = 0 := by
    have z : Function.curry (0 : X → ℝ) p.1 = fun _ => 0 := rfl
    simp [molecularDensity,shiftedAtomicMixedDensity,z,Function.curry]
  change (f p + g p)^2 = _ ∧ molecularDensity R n (f+g) p =
    molecularDensity R n f p + molecularDensity R n f (exchangeElectrons (R • n) p)
  rw [← exchange_density]
  change (f p + g p)^2 = (f p)^2 + (g p)^2 ∧ molecularDensity R n (f+g) p =
    molecularDensity R n f p + molecularDensity R n g p
  rcases disjoint_germs hR hn p with ha | hb
  · change f =ᶠ[𝓝 p] 0 at ha
    have eq1 : f + g =ᶠ[𝓝 p] g := by simpa using ha.add (EventuallyEq.rfl (f := g))
    rw [density_germ R n eq1,density_germ R n ha,zeroD,ha.eq_of_nhds]; simp
  · change g =ᶠ[𝓝 p] 0 at hb
    have eq1 : f + g =ᶠ[𝓝 p] f := by simpa using (EventuallyEq.rfl (f := f)).add hb
    rw [density_germ R n eq1,density_germ R n hb,zeroD,hb.eq_of_nhds]; simp

private lemma mass_integrable {R : ℝ} (hR : 0 < R) (n : E) :
    Integrable (fun p : X => (correlatedOrbital R n p.1 p.2)^2) := by
  obtain ⟨_,hV⟩ := localizedDipoleOrbital_lipschitz hR n
  have hc : Continuous (Function.uncurry (hydrogenProduct R)) := by
    have := (contDiff_hydrogenCutoff R).continuous
    unfold Function.uncurry hydrogenProduct localizedSlater; fun_prop
  have h : Continuous (Function.uncurry (correlatedOrbital R n)) :=
    hc.sub (continuous_const.mul hV.continuous)
  apply (h.pow 2).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_closedBall (0 : X) (R/4))
  intro p hp
  have hh : R/4 < ‖p.1‖ ∨ R/4 < ‖p.2‖ := by
    by_contra! h
    exact hp (by simpa [Metric.mem_closedBall,dist_zero_right,Prod.norm_def] using h)
  rcases hh with hx | hy
  · simp [Function.uncurry,correlatedOrbital,localizedDipoleOrbital,hydrogenProduct,localizedSlater,
      hydrogenCutoff_zero hR hx.le]
  · simp [Function.uncurry,correlatedOrbital,localizedDipoleOrbital,hydrogenProduct,localizedSlater,
      hydrogenCutoff_zero hR hy.le]

/-- At separated nuclei the exchanged copy doubles both spatial integrals exactly. -/
theorem singlet_trial_integrals {R : ℝ} (hR : 1 ≤ R) {n : E} (hn : ‖n‖=1) :
    (∫ p, (singletOrbital R n p)^2) = 2 * (∫ p : X, (correlatedOrbital R n p.1 p.2)^2) ∧
    (∫ p, singletMolecularForm R n p) = 2 * ∫ p, correlatedMolecularForm R n p := by
  obtain ⟨T,he,hT⟩ := exchange_equiv (R • n)
  have both (F : X → ℝ) (hi : Integrable F) :
      (∫ p, F p + F (exchangeElectrons (R • n) p)) = 2 * ∫ p, F p := by
    rw [← he]
    have hc : Integrable (fun p => F (T p)) := (hT.integrable_comp_emb T.measurableEmbedding).2 hi
    rw [integral_add hi hc,
      hT.integral_comp T.measurableEmbedding]; ring
  have hr : 0 < R := by linarith
  constructor
  · simp_rw [fun p => (singlet_split hr hn p).1]; exact both _ (mass_integrable hr n)
  · simp_rw [fun p => (singlet_split hr hn p).2]; exact both _ (correlated_molecular_energy hR hn).1

/-- The squared norm of the symmetric sum tends to two. -/
theorem tendsto_singlet_mass {n : E} (hn : ‖n‖ = 1) :
    Tendsto (fun R : ℝ => ∫ p, (singletOrbital R n p)^2) atTop (𝓝 2) := by
  have h := (tendsto_correlated_trial_mass hn).const_mul 2
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  rw [(singlet_trial_integrals hR hn).1]
  simp_rw [correlatedOrbital_sq]
  rfl

/-- The exchange-symmetric spatial trial attains the negative Galerkin
coefficient in its normalized shifted molecular Rayleigh quotient. -/
theorem tendsto_singlet_molecular_quotient {n : E} (hn : ‖n‖=1) :
    Tendsto (fun R : ℝ => R^6 * (∫ p, singletMolecularForm R n p) /
      (∫ p, (singletOrbital R n p)^2)) atTop (𝓝 (-(6313807/971504 : ℝ))) := by
  apply (tendsto_correlated_molecular_quotient hn).congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  obtain ⟨hm,he⟩ := singlet_trial_integrals hR hn
  rw [hm,he]; ring

/-- At sufficiently large separations the symmetric trial can be normalized and
its shifted energy per unit mass is strictly below the 6.49 benchmark. -/
theorem eventually_singlet_quotient_lt {n : E} (hn : ‖n‖ = 1) :
    ∀ᶠ R : ℝ in atTop, 0 < (∫ p, (singletOrbital R n p)^2) ∧
      (∫ p, singletMolecularForm R n p) / (∫ p, (singletOrbital R n p)^2) <
        -(649/100) / R^6 := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_singlet_mass hn).eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 2)),
    (tendsto_singlet_molecular_quotient hn).eventually
      (gt_mem_nhds (by norm_num : -(6313807/971504 : ℝ) < -(649/100)))] with R hR hm he
  refine ⟨hm, (lt_div_iff₀ (pow_pos hR 6)).2 ?_⟩
  rw [div_mul_eq_mul_div₀, mul_comm _ (R^6)]
  exact he

end QM.Dispersion
