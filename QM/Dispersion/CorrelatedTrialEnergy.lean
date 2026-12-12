/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.SpatialDipoleEnergy

/-!
# Rayleigh quotient of the localized correlated hydrogen trial

The spatial trial subtracts the localized dipole orbital from the localized
product with coefficient R⁻³. Its kinetic energy is evaluated using both
Cartesian gradients.

## Main results

* `correlated_molecular_energy` evaluates the shifted molecular quadratic form.
* `tendsto_correlated_molecular_quotient` gives its normalized large-distance limit.
-/

namespace QM.Dispersion

open MeasureTheory Set Real Filter HydrogenPair
open scoped Topology RealInnerProductSpace
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "X" => (E × E)
local notation "m" => (volume : Measure X)

/-- Localized neutral product with the dipole correction at order R⁻³. -/
noncomputable def correlatedOrbital (R : ℝ) (n x y : E) : ℝ :=
  hydrogenProduct R x y - (1 / R^3) * localizedDipoleOrbital R n x y

/-- Molecular quadratic-form density shifted by the energy of two isolated atoms. -/
noncomputable def correlatedMolecularForm (R : ℝ) (n : E) (p : X) : ℝ :=
  let f := correlatedOrbital R n
  shiftedAtomicMixedDensity f f p + interatomicCoulomb R n p * (f p.1 p.2)^2

/-- The probability density is the square of the correlated spatial orbital. -/
theorem correlatedOrbital_sq (R : ℝ) (n : E) (p : X) :
    (correlatedOrbital R n p.1 p.2)^2 = correlatedTrialDensity R n p := by
  have he (r : ℝ) : exp (-2*r) = exp (-r)^2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  simp only [correlatedOrbital, localizedDipoleOrbital, hydrogenProduct, localizedSlater,
    correlatedTrialDensity, hydrogenProductDensity, slaterMoment, pow_zero, one_mul, he]
  ring

private noncomputable def gx (f : E → E → ℝ) (p : X) := gradient (fun x => f x p.2) p.1
private noncomputable def gy (f : E → E → ℝ) (p : X) := gradient (f p.1) p.2

private lemma grad_meas {f : E → E → ℝ} (hc : Continuous (Function.uncurry f)) :
    Measurable (gx f) ∧ Measurable (gy f) := by
  have hy {g : E → E → ℝ} (h : Continuous (Function.uncurry g)) : Measurable (gy g) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp (measurable_fderiv_with_param ℝ h)
  exact ⟨(hy (g := fun x y => f y x) (hc.comp continuous_swap)).comp measurable_swap, hy hc⟩

private lemma scaled_grad_sq (c : ℝ) (f : E → ℝ) (x : E) :
    ‖gradient (fun z => c * f z) x‖^2 = c^2 * ‖gradient f x‖^2 := by
  change ‖gradient (c • f) x‖^2 = _
  rw [gradient, fderiv_const_smul_field]
  change ‖(InnerProductSpace.toDual ℝ E).symm (c • fderiv ℝ f x)‖^2 = _
  rw [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rfl

private structure FiniteTerms (f : E → E → ℝ) : Prop where
  cont : Continuous (Function.uncurry f)
  mass : Integrable (fun p : X => (f p.1 p.2)^2)
  dx : Integrable (fun p => ‖gx f p‖^2)
  dy : Integrable (fun p => ‖gy f p‖^2)
  vx : Integrable (fun p : X => ‖p.1‖⁻¹ * (f p.1 p.2)^2)
  vy : Integrable (fun p : X => ‖p.2‖⁻¹ * (f p.1 p.2)^2)

private lemma product_terms {R : ℝ} (hR : 0 < R) : FiniteTerms (hydrogenProduct R) := by
  let f := localizedSlater R
  have hc : Continuous f := by
    have := (contDiff_hydrogenCutoff R).continuous; unfold f localizedSlater; fun_prop
  have hm : Integrable (fun x : E => (f x)^2) := by
    apply (hc.pow 2).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) (R/4))
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_not_gt fun h => hx (by simp [f,localizedSlater,hydrogenCutoff_zero hR h.le])
  obtain ⟨hk,hv⟩ := integrable_hydrogen_cutoff_terms hR
  change Integrable (fun x : E => ‖gradient f x‖^2) at hk
  change Integrable (fun x : E => ‖x‖⁻¹ * (f x)^2) at hv
  have he (x y : E) : hydrogenProduct R x y = f x * f y / π := rfl
  constructor
  · change Continuous (fun p : X => f p.1 * f p.2 / π); fun_prop
  · apply ((hm.mul_prod hm).div_const (π^2)).congr
    filter_upwards with p; rw [he]; ring
  · apply ((hk.mul_prod hm).div_const (π^2)).congr
    filter_upwards with p
    have eqx : (fun x => hydrogenProduct R x p.2) = fun x => (f p.2/π)*f x := by funext x; rw [he]; ring
    simp only [gx, eqx, scaled_grad_sq]; ring
  · apply ((hm.mul_prod hk).div_const (π^2)).congr
    filter_upwards with p
    have eqy : hydrogenProduct R p.1 = fun y => (f p.1/π)*f y := by funext y; rw [he]; ring
    simp only [gy, eqy, scaled_grad_sq]; ring
  · apply ((hv.mul_prod hm).div_const (π^2)).congr
    filter_upwards with p; rw [he]; ring
  · apply ((hm.mul_prod hv).div_const (π^2)).congr
    filter_upwards with p; rw [he]; ring

private lemma dipole_terms {R : ℝ} (hR : 0 < R) (n : E) : FiniteTerms (localizedDipoleOrbital R n) := by
  obtain ⟨_,hk⟩ := localizedDipoleOrbital_lipschitz hR n
  obtain ⟨hx,hy⟩ := localizedDipoleOrbital_gradients hR n
  obtain ⟨vx,vy⟩ := localizedDipoleOrbital_nuclear_terms hR n
  exact ⟨hk.continuous,(localizedDipoleOrbital_sobolev hR n).1,hx,hy,vx,vy⟩

private lemma mixed_integrable {f g : E → E → ℝ} (hf : FiniteTerms f) (hg : FiniteTerms g) :
    Integrable (shiftedAtomicMixedDensity f g) := by
  have kin {a b : X → E} (ha : Measurable a) (hb : Measurable b)
      (ia : Integrable (fun p => ‖a p‖^2)) (ib : Integrable (fun p => ‖b p‖^2)) :
      Integrable (fun p => ⟪a p,b p⟫) := by
    have hc : Continuous (fun p : X => ⟪p.1,p.2⟫) := continuous_fst.inner continuous_snd
    apply (ia.add ib).mono' (hc.measurable.comp (ha.prodMk hb)).aestronglyMeasurable
    filter_upwards with p
    change |⟪a p,b p⟫| ≤ ‖a p‖^2 + ‖b p‖^2
    exact (abs_real_inner_le_norm ..).trans (by nlinarith [sq_nonneg (‖a p‖-‖b p‖),sq_nonneg (‖a p‖+‖b p‖)])
  have pot (w : X → ℝ) (hm : Measurable w) (hw : ∀ p, 0 ≤ w p)
      (ia : Integrable (fun p : X => w p * (f p.1 p.2)^2))
      (ib : Integrable (fun p : X => w p * (g p.1 p.2)^2)) :
      Integrable (fun p : X => w p * f p.1 p.2 * g p.1 p.2) := by
    apply (ia.add ib).mono' ((hm.mul hf.cont.measurable |>.mul hg.cont.measurable).aestronglyMeasurable)
    filter_upwards with p
    change |w p * f p.1 p.2 * g p.1 p.2| ≤ _
    rw [abs_mul,abs_mul,abs_of_nonneg (hw p)]
    have h := mul_le_mul_of_nonneg_left (show |f p.1 p.2| * |g p.1 p.2| ≤ (f p.1 p.2)^2+(g p.1 p.2)^2 by
      nlinarith [sq_nonneg (|f p.1 p.2|-|g p.1 p.2|),sq_abs (f p.1 p.2),sq_abs (g p.1 p.2),
        sq_nonneg (f p.1 p.2),sq_nonneg (g p.1 p.2)]) (hw p)
    simpa only [Pi.add_apply, mul_assoc, mul_add] using h
  have h0 := pot (fun _ => 1) measurable_const (fun _ => zero_le_one) (by simpa using hf.mass) (by simpa using hg.mass)
  have h1 := pot (fun p => ‖p.1‖⁻¹) measurable_fst.norm.inv (fun p => by positivity) hf.vx hg.vx
  have h2 := pot (fun p => ‖p.2‖⁻¹) measurable_snd.norm.inv (fun p => by positivity) hf.vy hg.vy
  have kx := kin (grad_meas hf.cont).1 (grad_meas hg.cont).1 hf.dx hg.dx
  have ky := kin (grad_meas hf.cont).2 (grad_meas hg.cont).2 hf.dy hg.dy
  apply (((kx.add ky).div_const 2).add ((h0.sub h1).sub h2)).congr
  filter_upwards with p
  dsimp [shiftedAtomicMixedDensity,gx,gy]; ring

private lemma product_diagonal {R : ℝ} (hR : 0 < R) {n : E} (hn : ‖n‖=1) :
    (∫ p, shiftedAtomicMixedDensity (hydrogenProduct R) (hydrogenProduct R) p) =
      ∫ p, hydrogenProductEnergyDensity (R • n) p := by
  let z := R • n
  have hz : ‖z‖ = R := by simp [z,norm_smul,abs_of_pos hR,hn]
  have hw := hydrogen_direct_energy_zero (by simp : Module.finrank ℝ E = 3) z
    (norm_pos_iff.mp (hz.trans_gt hR)) (hydrogenCutoff R) (contDiff_hydrogenCutoff R).continuous
    (fun t ht => hydrogenCutoff_zero hR (by simpa [hz] using ht.le))
  dsimp only at hw
  let W := fun p : X => (hydrogenCutoff R ‖p.1‖^2 * exp (-2*‖p.1‖)/π) *
    (hydrogenCutoff R ‖p.2‖^2 * exp (-2*‖p.2‖)/π) *
    (‖z‖⁻¹ + ‖z-p.1+p.2‖⁻¹ - ‖z-p.1‖⁻¹ - ‖z+p.2‖⁻¹)
  change Integrable W m ∧ (∫ p, W p) = 0 at hw
  have eqn (p : X) : hydrogenProductEnergyDensity z p =
      shiftedAtomicMixedDensity (hydrogenProduct R) (hydrogenProduct R) p + W p := by
    have he (r : ℝ) : exp (-2*r) = exp (-r)^2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
    simp only [hydrogenProductEnergyDensity, shiftedAtomicMixedDensity, hz, W, real_inner_self_eq_norm_sq,
      he]
    unfold hydrogenProduct localizedSlater; ring
  change _ = ∫ p, hydrogenProductEnergyDensity z p
  simp_rw [eqn]
  rw [integral_add (mixed_integrable (product_terms hR) (product_terms hR)) hw.1, hw.2, add_zero]

private lemma grad_sub_mul {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (c : ℝ) :
    gradient (fun z => f z - c * g z) x = gradient f x - c • gradient g x := by
  have hd := (hf.hasFDerivAt.sub (hg.hasFDerivAt.const_smul c)).fderiv
  unfold gradient
  change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (f - c • g) x) = _
  rw [hd, map_sub, map_smul]

private lemma split_correlated {R : ℝ} (hR : 0 < R) (n : E) :
    let U := hydrogenProduct R
    let V := localizedDipoleOrbital R n
    ∀ᵐ p : X, correlatedMolecularForm R n p = shiftedAtomicMixedDensity U U p -
      (2/R^3) * shiftedAtomicMixedDensity U V p + (1/R^6) * shiftedAtomicMixedDensity V V p +
      correlatedPotentialDensity R n p := by
  let U := hydrogenProduct R
  let V := localizedDipoleOrbital R n
  obtain ⟨K,hK⟩ := localizedDipoleOrbital_lipschitz hR n
  let : (volume : Measure X).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hx : ∀ᵐ p : X, p.1 ≠ 0 :=
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E)) (ν := volume)).ae (Measure.ae_ne _ 0)
  have hy : ∀ᵐ p : X, p.2 ≠ 0 :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E)) (ν := volume)).ae (Measure.ae_ne _ 0)
  filter_upwards [hx,hy,hK.ae_differentiableAt (μ := (volume : Measure X))] with p h1 h2 hd
  have hs (x : E) (hh : x ≠ 0) : DifferentiableAt ℝ (localizedSlater R) x := by
    have h : DifferentiableAt ℝ (fun z : E => ‖z‖) x := differentiableAt_id.norm ℝ hh
    have := (contDiff_hydrogenCutoff R).differentiable (by simp)
    unfold localizedSlater; fun_prop
  have ux : DifferentiableAt ℝ (fun x => U x p.2) p.1 := by
    unfold U hydrogenProduct; have := hs _ h1; fun_prop
  have uy : DifferentiableAt ℝ (U p.1) p.2 := by
    change DifferentiableAt ℝ (fun y => localizedSlater R p.1 * localizedSlater R y / π) p.2
    have := hs _ h2; fun_prop
  have vx := hd.comp p.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2).differentiableAt
  have vy := hd.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2).differentiableAt
  change DifferentiableAt ℝ (fun x => V x p.2) p.1 at vx
  change DifferentiableAt ℝ (V p.1) p.2 at vy
  change correlatedMolecularForm R n p = shiftedAtomicMixedDensity U U p - _ + _ + _
  rw [correlatedMolecularForm, correlatedPotentialDensity_eq, ← correlatedOrbital_sq]
  simp only [shiftedAtomicMixedDensity, correlatedOrbital]
  have gy := grad_sub_mul (c := 1/R^3) uy vy
  change gradient (correlatedOrbital R n p.1) p.2 = _ at gy
  rw [grad_sub_mul ux vx, gy]
  simp only [real_inner_self_eq_norm_sq, norm_sub_sq_real, norm_smul, real_inner_smul_right,
    mul_pow, Real.norm_eq_abs, sq_abs]
  dsimp only [U,V]; ring

/-- At every separation at least one bohr the shifted molecular quadratic form of
the correlated spatial trial is absolutely integrable. Its diagonal correction
is exactly the localized radial energy. -/
theorem correlated_molecular_energy {R : ℝ} (hR : 1 ≤ R) {n : E} (hn : ‖n‖ = 1) :
    Integrable (correlatedMolecularForm R n) ∧ (∫ p, correlatedMolecularForm R n p) =
      (∫ p, hydrogenProductEnergyDensity (R • n) p) +
      (1 / R^6) * dipoleRadialEnergy (localizedRadialTrial R) + ∫ p, correlatedPotentialDensity R n p := by
  have hr : 0 < R := by linarith
  obtain ⟨_,_,hi⟩ := correlated_interatomic_energy hn
  have ia := mixed_integrable (product_terms hr) (product_terms hr)
  have ib := (mixed_integrable (product_terms hr) (dipole_terms hr n)).const_mul (2/R^3)
  have ic := (integrable_dipole_atomic_diagonal hr n).const_mul (1/R^6)
  have id' : Integrable (correlatedPotentialDensity R n) := (hi R hR).1
  have he := split_correlated hr n
  refine ⟨(((ia.sub ib).add ic).add id').congr (he.mono fun _ h => h.symm), ?_⟩
  rw [integral_congr_ae he]
  have hzero := hydrogen_mixed_atomic_energy R n
  change (∫ p, shiftedAtomicMixedDensity (hydrogenProduct R) (localizedDipoleOrbital R n) p) = 0 at hzero
  rw [integral_add (f := fun p => shiftedAtomicMixedDensity _ _ p - _ * shiftedAtomicMixedDensity _ _ p +
    _ * shiftedAtomicMixedDensity _ _ p) ((ia.sub ib).add ic) id',
    integral_add (f := fun p => shiftedAtomicMixedDensity _ _ p - _ * shiftedAtomicMixedDensity _ _ p) (ia.sub ib) ic,
    integral_sub ia ib,
    integral_const_mul, integral_const_mul, hzero, mul_zero, sub_zero,
    product_diagonal hr hn, localized_dipole_atomic_energy hr hn]

/-- The normalized shifted energy of the correlated spatial trial tends on the
London scale to minus the certified Galerkin coefficient. -/
theorem tendsto_correlated_molecular_quotient {n : E} (hn : ‖n‖ = 1) :
    Tendsto (fun R : ℝ => R^6 * (∫ p, correlatedMolecularForm R n p) /
      (∫ p : X, (correlatedOrbital R n p.1 p.2)^2)) atTop (𝓝 (-(6313807/971504 : ℝ))) := by
  let q : ℝ := 6313807/971504
  let I := fun R : ℝ => ∫ p, hydrogenProductEnergyDensity (R • n) p
  let M := fun R : ℝ => ∫ p, correlatedTrialDensity R n p
  have hm : Tendsto M atTop (𝓝 1) := tendsto_correlated_trial_mass hn
  have hu : Tendsto (fun R : ℝ => R^6 * I R) atTop (𝓝 0) := by
    have h := (tendsto_hydrogenProduct_quotient n hn).mul (tendsto_hydrogenCutoffMass.pow 2)
    simp only [zero_mul] at h
    apply h.congr'
    filter_upwards [tendsto_hydrogenCutoffMass.eventually_ne (by norm_num : (1:ℝ) ≠ 0)] with R hR
    rw [hydrogenProduct_mass]
    exact div_mul_cancel₀ _ (pow_ne_zero _ hR)
  have h := ((hu.div hm one_ne_zero).add (tendsto_localized_radial_energy.div hm one_ne_zero)).add
    (tendsto_normalized_correlated_potential hn)
  have lim : (0 : ℝ)/1 + q/1 + -(2*q) = -q := by ring
  rw [show (0:ℝ)/1 + 6313807/971504/1 + -(2*(6313807/971504)) = -q from lim] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have hr : R ≠ 0 := by linarith
  simp_rw [correlatedOrbital_sq]
  rw [(correlated_molecular_energy hR hn).2]
  dsimp only [M, I, Pi.div_apply, Pi.add_apply]
  simp only [MeasureTheory.Measure.volume_eq_prod E E]
  field_simp [hr]

end QM.Dispersion
