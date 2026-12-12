/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.Channels.AngularFlux
import ForMathlib.Analysis.HydrogenLower

/-!
# Weak divergence for an angular flux at a Coulomb centre
-/

namespace QM.Dispersion
open MeasureTheory Set Filter
open scoped Topology
open scoped RealInnerProductSpace
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "e" i => EuclideanSpace.single i (1 : ℝ)

/-- The degree-one radial component appearing after cancelling the trial
amplitude's zero at an atomic centre. -/
noncomputable def dipoleRadialProjection (p x : E) : E := (⟪p,x⟫ / ‖x‖) • x

/-- This radial component is globally Lipschitz, including at the origin. -/
theorem dipoleRadialProjection_lipschitz (p : E) :
    LipschitzWith (3*‖p‖₊) (dipoleRadialProjection p) := by
  let d (x : E) := ⟪p,x⟫/‖x‖
  have bound (x : E) : |d x| ≤ ‖p‖ := by
    by_cases hx : x = 0
    · simp [hx,d]
    dsimp only [d]
    rw [abs_div,abs_norm,div_le_iff₀ (norm_pos_iff.mpr hx)]
    exact abs_real_inner_le_norm p x
  have rad (x : E) : d x * ‖x‖ = ⟪p,x⟫ := by
    by_cases hx : x = 0
    · simp [hx,d]
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have diff : (d x-d y)*‖y‖ = d x*(‖y‖-‖x‖) + ⟪p,x-y⟫ := by
    rw [inner_sub_right,← rad x,← rad y]
    ring
  have term : |d x-d y| *‖y‖ ≤ 2*‖p‖*‖x-y‖ := by
    rw [← abs_of_nonneg (norm_nonneg y),← abs_mul,diff]
    have a := abs_add_le (d x*(‖y‖-‖x‖)) ⟪p,x-y⟫
    rw [abs_mul,abs_sub_comm ‖y‖ ‖x‖] at a
    linarith only [a,mul_le_mul (bound x) (abs_norm_sub_norm_le x y) (abs_nonneg _) (norm_nonneg _),
      abs_real_inner_le_norm p (x-y)]
  have split : dipoleRadialProjection p x - dipoleRadialProjection p y =
      d x • (x-y) + (d x-d y) • y := by
    change d x • x - d y • y = _
    rw [smul_sub,sub_smul]
    abel
  rw [dist_eq_norm,dist_eq_norm,split]
  apply (norm_add_le ..).trans
  simp only [norm_smul,Real.norm_eq_abs,NNReal.coe_mul,NNReal.coe_ofNat,coe_nnNorm]
  linarith only [term,mul_le_mul_of_nonneg_right (bound x) (norm_nonneg (x-y))]

/-- Cancelling the trial amplitude's radial zero removes the inverse
powers of the radius from the field itself. The right side extends
continuously across the centre for a smooth reduced profile. -/
theorem dipole_flux_cancel_radius (p x : E) (hx : x ≠ 0) {P : ℝ → ℝ}
    (hP : DifferentiableAt ℝ P (2*‖x‖)) (h : ℝ) :
    let r := ‖x‖
    let v := fun t => t*P t
    (2*deriv v (2*r)/r^2*⟪p,x⟫) • x +
      (v (2*r)/r^3 + h/(2*r)) • dipoleAngularFlux p x =
      (2*P (2*r) + r*h/2) • p +
        (4*deriv P (2*r)-h/2) • dipoleRadialProjection p x := by
  dsimp only
  rw [deriv_fun_mul (c := fun t : ℝ => t) differentiableAt_fun_id hP]
  simp only [deriv_id'',dipoleAngularFlux,dipoleRadialProjection,smul_sub,smul_smul]
  ext i
  simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  field_simp [norm_ne_zero_iff.mpr hx]
  ring

/-- Integration in a Cartesian direction ignores singularities confined to
the origin. An independent coordinate cuts away the exceptional lines. -/
theorem coordinate_flux_ibp (i : Fin 3) (W f : E → ℝ)
    (hW : ∀ x ≠ 0, DifferentiableAt ℝ W x) (hf : Differentiable ℝ f)
    (h₁ : Integrable fun x => fderiv ℝ W x (e i)*f x)
    (h₂ : Integrable fun x => W x*fderiv ℝ f x (e i))
    (h₀ : Integrable fun x => W x*f x) :
    (∫ x, W x*fderiv ℝ f x (e i)) = -(∫ x, fderiv ℝ W x (e i)*f x) := by
  obtain ⟨j,hji⟩ := exists_ne i
  let U := {x : E | x j ≠ 0}
  have hae : ∀ᵐ x ∂volume, x ∈ U :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).quasiMeasurePreserving.ae
      (p := fun y => y j ≠ 0) (Measure.ae_eval_ne (fun _ : Fin 3 => (volume : Measure ℝ)) j 0)
  classical
  let w := U.indicator W
  let d := U.indicator (fun x => fderiv ℝ W x (e i))
  have ew : w =ᵐ[volume] W := hae.mono fun _ hx => indicator_of_mem hx _
  have ed : d =ᵐ[volume] fun x => fderiv ℝ W x (e i) := hae.mono fun _ hx => indicator_of_mem hx _
  have jet (x : E) : HasLineDerivAt ℝ w (d x) x (e i) := by
    have stay (t : ℝ) : x+t • (e i) ∈ U ↔ x ∈ U := by simp [U,PiLp.add_apply,PiLp.smul_apply,hji]
    by_cases h : x ∈ U
    · have hx : x ≠ 0 := by intro hx; subst x; exact h rfl
      simpa [HasLineDerivAt,w,d,stay,h] using (hW x hx).hasFDerivAt.hasLineDerivAt (e i)
    · simp [HasLineDerivAt,w,d,stay,h,indicator_of_notMem,hasDerivAt_const]
  have k := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) (μ := volume) (f := w) (f' := d)
    (g := f) (g' := fun x => fderiv ℝ f x (e i))
    (h₁.congr (ed.symm.mul (EventuallyEq.refl _ _))) (h₂.congr (ew.symm.mul (EventuallyEq.refl _ _)))
    (h₀.congr (ew.symm.mul (EventuallyEq.refl _ _))) (fun x _ => jet x)
    (fun x _ => (hf x).hasFDerivAt.hasLineDerivAt (e i))
  exact (integral_congr_ae (ew.symm.mul (EventuallyEq.refl _ _))).trans
    (k.trans (congrArg Neg.neg (integral_congr_ae (ed.mul (EventuallyEq.refl _ _)))))

/-- On the support of a compact test, a locally Lipschitz component has
bounded directional derivative even if its value is singularly represented. -/
theorem integrable_flux_deriv_test {W f : E → ℝ} (hW : LocallyLipschitz W)
    (hf : Continuous f) (hc : HasCompactSupport f) (v : E) :
    Integrable fun x => fderiv ℝ W x v * f x := by
  obtain ⟨R,hR⟩ := hc.isCompact.isBounded.subset_ball (0:E)
  obtain ⟨K,hK⟩ := hW.locallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_closedBall (0:E) R)
  have m : Measurable (fun x => fderiv ℝ W x v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp (measurable_fderiv ℝ W)
  apply ((hf.integrable_of_hasCompactSupport hc).norm.const_mul ((K:ℝ)*‖v‖)).mono' (m.mul hf.measurable).aestronglyMeasurable
  filter_upwards with x
  by_cases hx : f x = 0
  · simp [hx]
  have loc : Metric.closedBall (0:E) R ∈ 𝓝 x :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (hR (subset_tsupport _ hx))) Metric.ball_subset_closedBall
  change ‖fderiv ℝ W x v * f x‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (((fderiv ℝ W x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitzOn ℝ loc hK) (norm_nonneg v))) (norm_nonneg _)

/-- Integration by parts through the Coulomb centre for a locally
Lipschitz flux tested against a compactly supported C¹ function. -/
theorem compact_coordinate_flux_ibp (i : Fin 3) {W f : E → ℝ} (hW : LocallyLipschitz W)
    (hd : ∀ x ≠ 0, DifferentiableAt ℝ W x) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    (∫ x, W x*fderiv ℝ f x (e i)) = -(∫ x, fderiv ℝ W x (e i)*f x) := by
  apply coordinate_flux_ibp i W f hd (hf.differentiable (by simp)) (integrable_flux_deriv_test hW hf.continuous hc _)
  · exact (hW.continuous.mul ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      ((hc.fderiv_apply ℝ _).mul_left)
  · exact (hW.continuous.mul hf.continuous).integrable_of_hasCompactSupport hc.mul_left

/-- The physical one-electron flux, continuously extended across the
nucleus by cancelling the dipole zero of its trial amplitude. -/
noncomputable def atomicDipoleFlux (p : E) (P h : ℝ → ℝ) (x : E) : E :=
  let r := ‖x‖
  Real.exp (-r) • ((2*P (2*r)+r*h (2*r)/2) • p +
    (4*deriv P (2*r)-h (2*r)/2) • dipoleRadialProjection p x)

theorem atomicDipoleFlux_locallyLipschitz (p : E) {P h : ℝ → ℝ}
    (hP : ContDiff ℝ ⊤ P) (hh : ContDiff ℝ ⊤ h) : LocallyLipschitz (atomicDipoleFlux p P h) := by
  let outer (z : ℝ × E) := Real.exp (-z.1) • ((2*P (2*z.1)+z.1*h (2*z.1)/2) • p +
    (4*deriv P (2*z.1)-h (2*z.1)/2) • z.2)
  have dP := hP.deriv' (n := ⊤)
  have sm : ContDiff ℝ ⊤ outer := by unfold outer; fun_prop
  have hl : LocallyLipschitz (fun x : E => ‖x‖) := lipschitzWith_one_norm.locallyLipschitz
  have ho : LocallyLipschitz outer := (sm.of_le (m := 1) le_top).locallyLipschitz
  change LocallyLipschitz (outer ∘ fun x => (‖x‖,dipoleRadialProjection p x))
  exact ho.comp (hl.prodMk (dipoleRadialProjection_lipschitz p).locallyLipschitz)

private theorem flux_raw (p x : E) (hx : x ≠ 0) {P h : ℝ → ℝ} (hP : DifferentiableAt ℝ P (2*‖x‖)) :
    let v := fun t => t*P t
    let r := ‖x‖
    atomicDipoleFlux p P h x =
      (Real.exp (-r)*2*deriv v (2*r)/r^2*⟪p,x⟫) • x +
      (Real.exp (-r)*(v (2*r)/r^3 + h (2*r)/(2*r))) • dipoleAngularFlux p x := by
  dsimp only
  unfold atomicDipoleFlux
  dsimp only
  rw [← dipole_flux_cancel_radius p x hx hP (h (2*‖x‖)),smul_add,smul_smul,smul_smul]
  congr 2
  ring

private theorem atomicDipoleFlux_deriv (p x : E) (hx : x ≠ 0) {P h : ℝ → ℝ}
    (hP : ContDiff ℝ ⊤ P) (hh : ContDiff ℝ ⊤ h) (j : Fin 3) :
    let v := fun t => t*P t
    let a := fun y : E => Real.exp (-‖y‖)*2*deriv v (2*‖y‖)/‖y‖^2 * ⟪p,y⟫ * y j
    let b := fun y : E => Real.exp (-‖y‖)*(v (2*‖y‖)/‖y‖^3 + h (2*‖y‖)/(2*‖y‖)) * dipoleAngularFlux p y j
    DifferentiableAt ℝ (fun y => atomicDipoleFlux p P h y j) x ∧
      fderiv ℝ (fun y => atomicDipoleFlux p P h y j) x (e j) = fderiv ℝ a x (e j) + fderiv ℝ b x (e j) := by
  intro v a b
  have eq : (fun y => atomicDipoleFlux p P h y j) =ᶠ[𝓝 x] fun y => a y + b y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    rw [flux_raw p y hy (hP.differentiable (by simp) _)]
    rfl
  have hv : ContDiff ℝ ⊤ v := contDiff_id.mul hP
  have dn : DifferentiableAt ℝ (fun y : E => ‖y‖) x := differentiableAt_id.norm ℝ hx
  have dt := dn.const_mul 2
  have hr := norm_ne_zero_iff.mpr hx
  have de := dn.neg.exp
  have dp := (innerSL ℝ p).differentiableAt (x := x)
  have dc : DifferentiableAt ℝ (fun y : E => y j) x := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).differentiableAt (x := x)
  have dv := ((hv.deriv' (n := ⊤)).differentiable (by simp) (2*‖x‖)).comp x dt
  have de2 := de.mul_const (2:ℝ)
  have du := de2.mul dv
  have da0 := du.mul ((dn.pow 2).inv (pow_ne_zero 2 hr))
  have da : DifferentiableAt ℝ a x := by
    simpa only [a,div_eq_mul_inv,Pi.mul_def,Pi.inv_def,Pi.pow_def,Pi.neg_def,Function.comp_def,innerSL_apply_apply] using (da0.mul dp).mul dc
  have h1 := (hv.differentiable (by simp) (2*‖x‖)).comp x dt
  have h2 := (hh.differentiable (by simp) (2*‖x‖)).comp x dt
  have kt := de.mul ((h1.mul ((dn.pow 3).inv (pow_ne_zero 3 hr))).add
    (h2.mul (dt.inv (mul_ne_zero (by norm_num) hr))))
  have db : DifferentiableAt ℝ b x := by
    simpa only [b,dipoleAngularFlux,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,div_eq_mul_inv,Pi.mul_def,Pi.inv_def,Pi.pow_def,Pi.neg_def,Pi.add_def,Pi.sub_def,Function.comp_def,innerSL_apply_apply] using
      kt.mul (((dn.pow 2).mul_const (p j)).sub (dp.mul dc))
  refine ⟨(da.add db).congr_of_eventuallyEq eq,?_⟩
  rw [eq.fderiv_eq,fderiv_fun_add da db]
  rfl

/-- The pointwise weighted divergence of the regular field equals the
radial differential action at positive radius. -/
theorem atomicDipoleFlux_action (p x : E) (hx : x ≠ 0) {P h : ℝ → ℝ}
    (hP : ContDiff ℝ ⊤ P) (hh : ContDiff ℝ ⊤ h) :
    dipoleFluxAction p x (fun t => t*P t) h =
      ∑ j, ((x j/‖x‖)*atomicDipoleFlux p P h x j -
        fderiv ℝ (fun y => atomicDipoleFlux p P h y j) x (e j)) := by
  let v := fun t => t*P t
  let g := fun r : ℝ => Real.exp (-r)*2*deriv v (2*r)/r^2
  have radial : (∑ j, (x j/‖x‖)*atomicDipoleFlux p P h x j) = ‖x‖*g ‖x‖*⟪p,x⟫ := by
    have comp (j : Fin 3) : (x j/‖x‖)*atomicDipoleFlux p P h x j =
        ‖x‖⁻¹*(atomicDipoleFlux p P h x j*x j) := by ring
    simp_rw [comp]
    rw [← Finset.mul_sum]
    have inn : (∑ j, atomicDipoleFlux p P h x j * x j) = ⟪x,atomicDipoleFlux p P h x⟫ := by
      simp only [PiLp.inner_apply,RCLike.inner_apply]
      rfl
    rw [inn,flux_raw p x hx (hP.differentiable (by simp) _),inner_add_right,
      real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,dipoleAngularFlux_tangent]
    dsimp only [g,v]
    field_simp [norm_ne_zero_iff.mpr hx]
    ring
  rw [Finset.sum_sub_distrib,radial]
  simp_rw [fun j => (atomicDipoleFlux_deriv p x hx hP hh j).2]
  rw [Finset.sum_add_distrib]
  unfold dipoleFluxAction
  dsimp only [g,v]
  ring

private theorem weighted_flux_weak (W : Fin 3 → E → ℝ)
    (w : ∀ j, LocallyLipschitz (W j))
    (diff : ∀ j x, x ≠ 0 → DifferentiableAt ℝ (W j) x)
    (src : E → ℝ) (action : ∀ x, x ≠ 0 → src x =
      ∑ j, ((x j/‖x‖)*W j x - fderiv ℝ (W j) x (e j)))
    (φ : E → ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    (∫ x, ∑ j, W j x * ((x j/‖x‖)*φ x + fderiv ℝ φ x (e j))) =
      ∫ x, src x * φ x := by
  let U (j : Fin 3) (x : E) := (x j/‖x‖)*φ x
  let D (j : Fin 3) (x : E) := fderiv ℝ (W j) x (e j)
  let d (j : Fin 3) (x : E) := fderiv ℝ φ x (e j)
  have m (j : Fin 3) : Measurable (fun x : E => x j / ‖x‖) :=
    (EuclideanSpace.proj j : E →L[ℝ] ℝ).continuous.measurable.div continuous_norm.measurable
  have ub (j : Fin 3) (x : E) : |x j/‖x‖| ≤ 1 := by
    by_cases hz : x=0
    · simp [hz]
    rw [abs_div,abs_norm,div_le_one (norm_pos_iff.mpr hz)]
    simpa [EuclideanSpace.inner_single_right] using abs_real_inner_le_norm x (e j)
  have mass (j) : Integrable fun x => W j x*U j x := by
    have hi : Integrable (fun x => W j x * φ x) volume := ((w j).continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
    apply hi.norm.mono' (((w j).continuous.measurable).mul ((m j).mul hφ.continuous.measurable)).aestronglyMeasurable
    filter_upwards with x
    change ‖W j x*((x j/‖x‖)*φ x)‖ ≤ ‖W j x*φ x‖
    simp only [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (ub j x)) (abs_nonneg _)
  have grad (j) : Integrable fun x => W j x*d j x :=
    ((w j).continuous.mul ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      ((hc.fderiv_apply ℝ _).mul_left)
  have div (j) : Integrable fun x => D j x*φ x := integrable_flux_deriv_test (w j) hφ.continuous hc _
  have parts (j) : (∫ x, W j x*d j x) = -(∫ x, D j x*φ x) :=
    compact_coordinate_flux_ibp j (w j) (diff j) hφ hc
  let L (j : Fin 3) (x : E) := W j x*U j x + W j x*d j x
  let R (j : Fin 3) (x : E) := W j x*U j x - D j x*φ x
  have eq (j : Fin 3) : (∫ x, L j x) = ∫ x, R j x := by
    unfold L R
    rw [integral_add (mass j) (grad j),integral_sub (mass j) (div j),parts,sub_eq_add_neg]
  change (∫ x, ∑ j, W j x*(U j x+d j x)) = _
  simp_rw [mul_add]
  change (∫ x, ∑ j, L j x) = _
  rw [integral_finsetSum _ (fun j _ => (show Integrable (L j) from (mass j).add (grad j)))]
  rw [Finset.sum_congr rfl (fun j _ => eq j)]
  rw [← integral_finsetSum _ (fun j _ => (show Integrable (R j) from (mass j).sub (div j)))]
  apply integral_congr_ae
  filter_upwards [Measure.ae_ne (volume : Measure E) (0:E)] with x hx
  rw [action x hx,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [R,U,D]
  ring

/-- Weak form of the weighted divergence across the nucleus. It holds
for arbitrary compact C¹ tests, including nonradial tests. -/
theorem atomicDipoleFlux_weak (p : E) {P h : ℝ → ℝ} (hP : ContDiff ℝ ⊤ P)
    (hh : ContDiff ℝ ⊤ h) (φ : E → ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    (∫ x, ∑ j, atomicDipoleFlux p P h x j *
      ((x j/‖x‖)*φ x + fderiv ℝ φ x (e j))) =
    ∫ x, dipoleFluxAction p x (fun t => t*P t) h * φ x := by
  have w (j : Fin 3) : LocallyLipschitz (fun x => atomicDipoleFlux p P h x j) := by
    change LocallyLipschitz ((EuclideanSpace.proj j : E →L[ℝ] ℝ) ∘ atomicDipoleFlux p P h)
    exact (EuclideanSpace.proj j : E →L[ℝ] ℝ).lipschitzWith.locallyLipschitz.comp
      (atomicDipoleFlux_locallyLipschitz p hP hh)
  exact weighted_flux_weak (fun j x => atomicDipoleFlux p P h x j) w
    (fun j x hx => (atomicDipoleFlux_deriv p x hx hP hh j).1)
    (fun x => dipoleFluxAction p x (fun t => t*P t) h)
    (fun x hx => atomicDipoleFlux_action p x hx hP hh) φ hφ hc

end QM.Dispersion
