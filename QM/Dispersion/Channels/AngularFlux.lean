/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import ForMathlib.Analysis.LaplacianCalculus
import QM.Dispersion.HydrogenDipole
import QM.Dispersion.HydrogenPair

/-!
# Tangential flux of a dipole angular factor

The polynomial vector field below avoids division by the electron radius.
Its contraction with any radial derivative vanishes, and its divergence
recovers a linear spherical harmonic in three dimensions.
-/

namespace QM.Dispersion
open scoped RealInnerProductSpace
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "e" i => EuclideanSpace.single i (1 : ℝ)

/-- The tangential projection of a constant vector, multiplied by the squared radius. -/
noncomputable def dipoleAngularFlux (p x : E) : E := ‖x‖^2 • p - ⟪p,x⟫ • x

theorem dipoleAngularFlux_tangent (p x : E) : ⟪x,dipoleAngularFlux p x⟫ = 0 := by
  rw [dipoleAngularFlux,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,real_inner_comm x p]
  ring

theorem dipoleAngularFlux_norm_sq (p x : E) :
    ‖dipoleAngularFlux p x‖^2 = ‖x‖^2*(‖x‖^2*‖p‖^2-⟪p,x⟫^2) := by
  simp only [dipoleAngularFlux,norm_sub_sq_real,norm_smul,real_inner_smul_left,real_inner_smul_right,
    mul_pow,Real.norm_eq_abs,sq_abs]
  ring

private lemma flux_component_deriv (p x : E) (i : Fin 3) :
    fderiv ℝ (fun y => dipoleAngularFlux p y i) x (e i) =
      2*x i*p i - (p i*x i + ⟪p,x⟫) := by
  let c := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i)
  have dn := (hasFDerivAt_id (𝕜 := ℝ) x).norm_sq
  have ds := ((innerSL ℝ p).hasFDerivAt.mul c.hasFDerivAt (x := x))
  have hd := (dn.mul_const (p i)).sub ds
  change fderiv ℝ (fun y : E => ‖y‖^2*p i-⟪p,y⟫*y i) x (e i) = _
  have hd' : HasFDerivAt (fun y : E => ‖y‖^2*p i-⟪p,y⟫*y i) _ x := hd
  rw [hd'.fderiv]
  simp [c,EuclideanSpace.inner_single_right,innerSL_apply_apply]
  ring

/-- Divergence in the three Cartesian directions. -/
theorem dipoleAngularFlux_div (p x : E) :
    (∑ i, fderiv ℝ (fun y => dipoleAngularFlux p y i) x (e i)) = -2*⟪p,x⟫ := by
  simp_rw [flux_component_deriv]
  have h (i : Fin 3) : 2*x i*p i - (p i*x i+⟪p,x⟫) = x i*p i-⟪p,x⟫ := by ring
  simp_rw [h]
  rw [Finset.sum_sub_distrib]
  have s : (∑ i, x i*p i) = ⟪p,x⟫ := by simp [PiLp.inner_apply,RCLike.inner_apply]
  rw [s]
  simp
  ring

/-- Differentiating a radial multiplier introduces no extra divergence.
This pointwise formula applies away from the atomic centre, including to
the singular radial profiles in the residual certificate. -/
theorem radial_dipoleAngularFlux_div (p x : E) (hx : x ≠ 0) {g : ℝ → ℝ} {a : ℝ}
    (dg : HasDerivAt g a ‖x‖) :
    (∑ i, fderiv ℝ (fun y : E => g ‖y‖ * dipoleAngularFlux p y i) x (e i)) =
      -2*g ‖x‖*⟪p,x⟫ := by
  have dm := ForMathlib.hasFDerivAt_comp_norm_clm_sub (ContinuousLinearMap.id ℝ E) 0 hx
    (by simpa using dg)
  simp only [ContinuousLinearMap.id_apply,sub_zero,ContinuousLinearMap.comp_id] at dm
  have comp (i : Fin 3) : DifferentiableAt ℝ (fun y : E => dipoleAngularFlux p y i) x := by
    change DifferentiableAt ℝ (fun y : E => ‖y‖^2 * p i - (innerSL ℝ p) y * (EuclideanSpace.proj i) y) x
    exact (((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq.mul_const (p i)).sub
      (((innerSL ℝ p).hasFDerivAt).mul ((EuclideanSpace.proj i).hasFDerivAt))).differentiableAt
  have term (i : Fin 3) : fderiv ℝ (fun y : E => g ‖y‖ * dipoleAngularFlux p y i) x (e i) =
      g ‖x‖*fderiv ℝ (fun y => dipoleAngularFlux p y i) x (e i) +
      (a/‖x‖)*(x i*dipoleAngularFlux p x i) := by
    have d := dm.mul (comp i).hasFDerivAt
    have d' : HasFDerivAt (fun y : E => g ‖y‖ * dipoleAngularFlux p y i) _ x := d
    rw [d'.fderiv]
    simp [innerSL_apply_apply,EuclideanSpace.inner_single_right]
    ring
  simp_rw [term]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,dipoleAngularFlux_div]
  have zero : (∑ i, x i*dipoleAngularFlux p x i) = 0 := by
    simpa [PiLp.inner_apply,RCLike.inner_apply,mul_comm] using dipoleAngularFlux_tangent p x
  rw [zero]; ring

/-- Divergence of the radial component of a dipole flux. -/
theorem radial_dipoleRadialFlux_div (p x : E) (hx : x ≠ 0) {g : ℝ → ℝ} {a : ℝ}
    (dg : HasDerivAt g a ‖x‖) :
    (∑ i, fderiv ℝ (fun y : E => g ‖y‖ * ⟪p,y⟫ * y i) x (e i)) =
      (‖x‖*a + 4*g ‖x‖)*⟪p,x⟫ := by
  have dm := ForMathlib.hasFDerivAt_comp_norm_clm_sub (ContinuousLinearMap.id ℝ E) 0 hx
    (by simpa using dg)
  simp only [ContinuousLinearMap.id_apply,sub_zero,ContinuousLinearMap.comp_id] at dm
  have term (i : Fin 3) : fderiv ℝ (fun y : E => g ‖y‖ * ⟪p,y⟫ * y i) x (e i) =
      (a/‖x‖*⟪p,x⟫)*(x i)^2 + g ‖x‖*(x i*p i) + g ‖x‖*⟪p,x⟫ := by
    have d := (dm.mul (innerSL ℝ p).hasFDerivAt).mul ((EuclideanSpace.proj i).hasFDerivAt)
    have d' : HasFDerivAt (fun y : E => g ‖y‖ * ⟪p,y⟫ * y i) _ x := d
    rw [d'.fderiv]
    simp [innerSL_apply_apply,EuclideanSpace.inner_single_right]
    ring
  simp_rw [term]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have hnorm : (∑ i, (x i)^2) = ‖x‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply,RCLike.inner_apply,pow_two]
    rfl
  have hinner : (∑ i, x i*p i) = ⟪p,x⟫ := by simp [PiLp.inner_apply,RCLike.inner_apply]
  rw [hnorm,hinner]
  simp
  field_simp [norm_ne_zero_iff.mpr hx]
  ring

/-- The weighted negative divergence of the radial part of the trial
gradient. The radial variable of the trial profile is twice the radius. -/
theorem dipole_trial_radial_div (p x : E) (hx : x ≠ 0) {v : ℝ → ℝ}
    (hv : DifferentiableAt ℝ (deriv v) (2*‖x‖)) :
    let g := fun r : ℝ => Real.exp (-r)*2*deriv v (2*r)/r^2;
    -(∑ i, fderiv ℝ (fun y : E => g ‖y‖ * ⟪p,y⟫ * y i) x (e i)) +
      ‖x‖*g ‖x‖*⟪p,x⟫ =
      Real.exp (-‖x‖)*⟪p,x⟫/‖x‖*
        (-4*deriv (deriv v) (2*‖x‖)+(4-4/‖x‖)*deriv v (2*‖x‖)) := by
  dsimp only
  let r := ‖x‖
  have hr : r ≠ 0 := norm_ne_zero_iff.mpr hx
  have dv := hv.hasDerivAt.comp r ((hasDerivAt_id r).const_mul 2)
  have de := Real.hasDerivAt_exp (-r) |>.comp r (hasDerivAt_neg' r)
  have dg := (((de.mul_const 2).mul dv).div ((hasDerivAt_id r).pow 2) (pow_ne_zero 2 hr))
  rw [radial_dipoleRadialFlux_div p x hx (g := fun r => Real.exp (-r)*2*deriv v (2*r)/r^2) dg]
  change -((r * _ + _) * _) + _ = _
  dsimp [Function.comp_def,id,r] at *
  field_simp [norm_ne_zero_iff.mpr hx]
  ring

/-- Weighted negative divergence of the radial trial gradient and the
tangential residual correction in one electron position. -/
noncomputable def dipoleFluxAction (p x : E) (v h : ℝ → ℝ) : ℝ :=
  let g := fun r : ℝ => Real.exp (-r)*2*deriv v (2*r)/r^2
  let k := fun r : ℝ => Real.exp (-r)*(v (2*r)/r^3 + h (2*r)/(2*r));
  -(∑ i, fderiv ℝ (fun y : E => g ‖y‖ * ⟪p,y⟫ * y i) x (e i)) +
      ‖x‖*g ‖x‖*⟪p,x⟫ -
      (∑ i, fderiv ℝ (fun y : E => k ‖y‖ * dipoleAngularFlux p y i) x (e i))

/-- The radial and tangential fields recover twice the shifted hydrogen
operator on a dipole profile and one copy of the assigned residual. -/
theorem dipole_trial_flux_action (p x : E) (hx : x ≠ 0) {v h : ℝ → ℝ}
    (hv : DifferentiableAt ℝ v (2*‖x‖)) (hvv : DifferentiableAt ℝ (deriv v) (2*‖x‖))
    (hh : DifferentiableAt ℝ h (2*‖x‖)) :
    dipoleFluxAction p x v h =
      Real.exp (-‖x‖)*⟪p,x⟫/‖x‖*
        (2*HydrogenPair.dipoleRadialOp v (2*‖x‖) + h (2*‖x‖)) := by
  unfold dipoleFluxAction
  dsimp only
  rw [dipole_trial_radial_div p x hx hvv]
  let r := ‖x‖
  have hr : r ≠ 0 := norm_ne_zero_iff.mpr hx
  have dv := hv.hasDerivAt.comp r ((hasDerivAt_id r).const_mul 2)
  have dh := hh.hasDerivAt.comp r ((hasDerivAt_id r).const_mul 2)
  have de := Real.hasDerivAt_exp (-r) |>.comp r (hasDerivAt_neg' r)
  have dk := de.mul ((dv.div ((hasDerivAt_id r).pow 3) (pow_ne_zero 3 hr)).add
    (dh.div ((hasDerivAt_id r).const_mul 2) (mul_ne_zero (by norm_num) hr)))
  rw [radial_dipoleAngularFlux_div p x hx (g := fun r => Real.exp (-r)*(v (2*r)/r^3 + h (2*r)/(2*r))) dk]
  unfold HydrogenPair.dipoleRadialOp
  field_simp [norm_ne_zero_iff.mpr hx]
  ring

/-- Orthogonality separates the radial and tangential contributions to
the squared certificate norm before integrating over the two spheres. -/
theorem dipole_flux_norm_sq (p x : E) (g k : ℝ) :
    ‖(g*⟪p,x⟫) • x + k • dipoleAngularFlux p x‖^2 =
      (g*⟪p,x⟫)^2*‖x‖^2 + k^2*‖x‖^2*(‖x‖^2*‖p‖^2-⟪p,x⟫^2) := by
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,dipoleAngularFlux_tangent]
  simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,dipoleAngularFlux_norm_sq]
  ring

open HydrogenPair in
/-- Away from both nuclei the sum of the two weighted divergences is
twice the Cartesian dipole source of the normalized 1s product. -/
theorem dipole_pair_flux_action (n x y : E) (hx : x ≠ 0) (hy : y ≠ 0) :
    let T := fun z : E => z - (3*⟪n,z⟫) • n
    let V := amplitude trial
    let H := amplitude residual
    Real.exp (-‖y‖)/(Real.pi*‖y‖) * dipoleFluxAction (T y) x
      (fun t => V (t,2*‖y‖)) (fun t => H (t,2*‖y‖)) +
    Real.exp (-‖x‖)/(Real.pi*‖x‖) * dipoleFluxAction (T x) y
      (fun t => V (2*‖x‖,t)) (fun t => H (2*‖x‖,t)) =
      2*(Real.exp (-‖x‖)*Real.exp (-‖y‖)/Real.pi)*hydrogenDipole n x y := by
  dsimp only
  have smL (P : Poly) : ContDiff ℝ ⊤ (fun t : ℝ => amplitude P (t,2*‖y‖)) :=
    (amplitude_smooth P).comp (contDiff_id.prodMk contDiff_const)
  have smR (P : Poly) : ContDiff ℝ ⊤ (fun t : ℝ => amplitude P (2*‖x‖,t)) :=
    (amplitude_smooth P).comp (contDiff_const.prodMk contDiff_id)
  have smoothDeriv {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) : Differentiable ℝ (deriv f) :=
    (hf.deriv' (n := ⊤)).differentiable (by simp)
  rw [dipole_trial_flux_action _ x hx ((smL trial).differentiable (by simp) _)
      (smoothDeriv (smL trial) _) ((smL residual).differentiable (by simp) _),
    dipole_trial_flux_action _ y hy ((smR trial).differentiable (by simp) _)
      (smoothDeriv (smR trial) _) ((smR residual).differentiable (by simp) _)]
  have he := residual_eq_source_sub_op (x := (2*‖x‖,2*‖y‖))
    (mul_pos (by norm_num) (norm_pos_iff.mpr hx)) (mul_pos (by norm_num) (norm_pos_iff.mpr hy))
  have hs : amplitude source (2*‖x‖,2*‖y‖) = ‖x‖*‖y‖ := by
    norm_num [source,amplitude,Term.value,denominator]
    ring
  rw [hs,pairRadialOp] at he
  rw [he]
  simp only [hydrogenDipole,inner_sub_left,real_inner_smul_left,real_inner_comm y x]
  field_simp [Real.pi_ne_zero,norm_ne_zero_iff.mpr hx,norm_ne_zero_iff.mpr hy]
  ring

end QM.Dispersion
