/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.RadialKinetic

/-!
# Weak residual for the hydrogen dipole trial

Integration by parts in each radius pairs the polynomial differential residual
with arbitrary smooth compactly supported tests on the positive quadrant. The
radial density makes the boundary flux vanish at either axis.

## Main results

* `trial_weak_residual` identifies the mixed Dirichlet form of the trial with
  the source minus the certified polynomial residual.
* `radial_variational_enclosure` encloses the supremum of the London functional
  on the trial plus smooth compact perturbations.
-/

namespace QM.Dispersion.HydrogenPair

open MeasureTheory Set Real
local notation "X" => (ℝ × ℝ)
local notation "μ" => (volume.restrict (Ioi (0 : ℝ)))
local notation "ν" => (Measure.prod μ μ)

private noncomputable def dx (f : X → ℝ) (x : X) := fderiv ℝ f x (1,0)

private lemma dx_smooth {f : X → ℝ} (hf : ContDiff ℝ ⊤ f) : ContDiff ℝ ⊤ (dx f) :=
  (hf.fderiv_right (m := ⊤) (by simp)).clm_apply contDiff_const

private lemma dx_slice {f : X → ℝ} (hf : ContDiff ℝ ⊤ f) (t s : ℝ) :
    deriv (fun z => f (z,s)) t = dx f (t,s) :=
  ((hf.differentiable (by simp) (t,s)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t s))).deriv

private noncomputable def leftFlux (f g : X → ℝ) (x : X) :=
  (x.1^2 * exp (-x.1) * dx f x * radialWeight x.2) * g x

private lemma flux_smooth {f g : X → ℝ} (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) :
    ContDiff ℝ ⊤ (leftFlux f g) := by
  have := dx_smooth hf
  unfold leftFlux radialWeight
  fun_prop

private lemma compact_integrable {h : X → ℝ} (hc : Continuous h) (hs : HasCompactSupport h) :
    Integrable h ν := by
  rw [Measure.prod_restrict]
  exact (hc.integrable_of_hasCompactSupport hs).integrableOn

private lemma flux_integrable {f g : X → ℝ} (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g)
    (hs : HasCompactSupport g) : Integrable (dx (leftFlux f g)) ν := by
  apply compact_integrable (dx_smooth (flux_smooth hf hg)).continuous
  exact (show HasCompactSupport (leftFlux f g) from hs.mul_left).fderiv_apply ℝ (1,0)

private lemma flux_integral {f g : X → ℝ} (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g)
    (hs : HasCompactSupport g) : (∫ x, dx (leftFlux f g) x ∂ν) = 0 := by
  rw [integral_prod_symm _ (flux_integrable hf hg hs)]
  have eqn (s : ℝ) : (∫ t in Ioi 0, dx (leftFlux f g) (t,s)) = 0 := by
    let j (t : ℝ) := (t,s)
    have hj : Isometry j := Isometry.of_dist_eq (fun _ _ => dist_prod_same_right)
    have hj' : ContDiff ℝ ⊤ j := contDiff_id.prodMk contDiff_const
    have cs := (show HasCompactSupport (leftFlux f g) from hs.mul_left).comp_isClosedEmbedding hj.isClosedEmbedding
    have h := HasCompactSupport.integral_Ioi_deriv_eq (((flux_smooth hf hg).comp hj').of_le le_top) cs 0
    change (∫ t in Ioi 0, deriv (fun z => leftFlux f g (z,s)) t) = -leftFlux f g (0,s) at h
    simp_rw [dx_slice (flux_smooth hf hg)] at h
    simpa only [leftFlux, zero_pow (by decide : 2 ≠ 0), zero_mul, neg_zero] using h
  simp_rw [eqn]; simp

private noncomputable def leftMixed (f g : X → ℝ) (x : X) :=
  exp (-x.1) * (x.1^2 * dx f x * dx g x + 2*f x*g x) * radialWeight x.2

private lemma left_identity {f g : X → ℝ} (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g)
    (t s : ℝ) (ht : 0 < t) :
    leftMixed f g (t,s) =
      dipoleRadialOp (fun z => f (z,s)) t * g (t,s) * radialWeight t * radialWeight s +
        dx (leftFlux f g) (t,s) := by
  let v (z : ℝ) := f (z,s)
  let h (z : ℝ) := g (z,s)
  have hv : ContDiff ℝ ⊤ v := hf.comp (contDiff_id.prodMk contDiff_const)
  have hh : ContDiff ℝ ⊤ h := hg.comp (contDiff_id.prodMk contDiff_const)
  have hv' : ContDiff ℝ 1 (deriv v) := (hv.of_le (show 1+1 ≤ ⊤ by exact le_top)).deriv'
  have dv := hv'.differentiable one_ne_zero t
  have eqn : (fun z => leftFlux f g (z,s)) =
      fun z => (z^2 * exp (-z) * deriv v z * radialWeight s) * h z := by
    funext z; rw [leftFlux, ← dx_slice hf]
  have hd := (((((hasDerivAt_id t).pow 2).mul (hasDerivAt_id t).neg.exp).mul dv.hasDerivAt).mul_const
    (radialWeight s)).mul ((hh.differentiable (by simp) t).hasDerivAt)
  have hd' : deriv (fun z => (z^2 * exp (-z) * deriv v z * radialWeight s) * h z) t = _ := hd.deriv
  rw [← dx_slice (flux_smooth hf hg), eqn, hd']
  unfold leftMixed dipoleRadialOp
  rw [← dx_slice hf, ← dx_slice hg]
  dsimp only [v,h,id,radialWeight,Pi.pow_apply,Pi.mul_apply,Pi.neg_apply]
  field_simp [ht.ne']; ring

private noncomputable def mixedDensity (f g : X → ℝ) (x : X) :=
  leftMixed f g x + leftMixed (f ∘ Prod.swap) (g ∘ Prod.swap) x.swap

private lemma positive_radii : ∀ᵐ x : X ∂ν, 0 < x.1 ∧ 0 < x.2 := by
  have pos : ∀ᵐ r : ℝ ∂μ, 0 < r := ae_restrict_mem measurableSet_Ioi
  exact (Measure.quasiMeasurePreserving_fst.ae pos).and (Measure.quasiMeasurePreserving_snd.ae pos)

private lemma sym_smooth {f : X → ℝ} (hf : ContDiff ℝ ⊤ f) : ContDiff ℝ ⊤ (f ∘ Prod.swap) :=
  hf.comp (contDiff_snd.prodMk contDiff_fst)

private lemma sym_support {f : X → ℝ} (hs : HasCompactSupport f) : HasCompactSupport (f ∘ Prod.swap) :=
  hs.comp_isClosedEmbedding (Homeomorph.prodComm ℝ ℝ).isClosedEmbedding

/-- Polarized dipole Dirichlet form, with both coordinate contributions and
the normalized angular factor. -/
noncomputable def radialMixedForm (f g : X → ℝ) : ℝ :=
  (2/3 : ℝ) * ∫ x, mixedDensity f g x ∂ν

/-- The arithmetic residual represents the weak residual of the actual
Dirichlet form on smooth compactly supported tests, including tests at the axes. -/
theorem trial_weak_residual {g : X → ℝ} (hg : ContDiff ℝ ⊤ g) (hs : HasCompactSupport g) :
    radialMixedForm (amplitude trial) g =
      (2/3 : ℝ) * ∫ x, (amplitude source x - amplitude residual x) * g x *
        radialWeight x.1 * radialWeight x.2 ∂ν := by
  let f := amplitude trial
  have hf := amplitude_smooth trial
  have hf' : ContDiff ℝ ⊤ (f ∘ Prod.swap) := sym_smooth hf
  have hg' := sym_smooth hg
  have hs' := sym_support hs
  let A (x : X) := (amplitude source x-amplitude residual x)*g x*radialWeight x.1*radialWeight x.2
  have hA : Integrable A ν := by
    apply compact_integrable
    · have h₁ := (amplitude_smooth source).continuous
      have h₂ := (amplitude_smooth residual).continuous
      have := hg.continuous
      dsimp [A,radialWeight]; fun_prop
    · exact (hs.mul_left.mul_right).mul_right
  let B := dx (leftFlux f g)
  let C := dx (leftFlux (f ∘ Prod.swap) (g ∘ Prod.swap))
  have hb : Integrable B ν := flux_integrable hf hg hs
  have hc : Integrable C ν := flux_integrable hf' hg' hs'
  have ee : (fun x => leftMixed f g x + leftMixed (f ∘ Prod.swap) (g ∘ Prod.swap) x.swap)
      =ᵐ[ν] fun x => A x + B x + C x.swap := by
    filter_upwards [positive_radii] with x hx
    obtain ⟨ht,hs₀⟩ := hx
    obtain ⟨t,s⟩ := x
    simp only [Prod.swap_prod_mk]
    rw [left_identity hf hg t s ht, left_identity hf' hg' s t hs₀]
    have eqn := residual_eq_source_sub_op (x := (t,s)) ht hs₀
    change amplitude residual (t,s) = _ at eqn
    dsimp only [pairRadialOp] at eqn
    dsimp only [A,B,C,Prod.swap,Function.comp_apply,f]
    rw [eqn]; ring
  unfold radialMixedForm mixedDensity
  have hsum := integral_add (hA.add hb) hc.swap
  simp only [Pi.add_apply,Function.comp_apply] at hsum
  rw [integral_congr_ae ee, hsum, integral_add hA hb, integral_prod_swap C]
  rw [show (∫ x, B x ∂ν) = 0 from flux_integral hf hg hs,
    show (∫ x, C x ∂ν) = 0 from flux_integral hf' hg' hs', add_zero, add_zero]

private lemma left_compact {f g : X → ℝ} (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g)
    (hs : HasCompactSupport g) : Integrable (leftMixed f g) ν := by
  apply compact_integrable
  · have := (dx_smooth hf).continuous
    have := (dx_smooth hg).continuous
    have := hf.continuous
    have := hg.continuous
    unfold leftMixed radialWeight
    fun_prop
  · have hd : HasCompactSupport (dx g) := hs.fderiv_apply ℝ (1,0)
    exact ((hd.mul_left.add hs.mul_left).mul_left).mul_right

private lemma mixed_compact {f g : X → ℝ} (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g)
    (hs : HasCompactSupport g) : Integrable (mixedDensity f g) ν :=
  (left_compact hf hg hs).add (left_compact (sym_smooth hf) (sym_smooth hg) (sym_support hs)).swap

private lemma left_diag {g : X → ℝ} (hg : ContDiff ℝ ⊤ g) (t s : ℝ) :
    sliceEnergyDensity (fun z => g (z,s)) t * radialWeight s = leftMixed g g (t,s) := by
  simp only [sliceEnergyDensity,leftMixed,dx_slice hg]; ring

private lemma diag_eq_energy {f : X → ℝ} (hf : ContDiff ℝ ⊤ f) :
    radialMixedForm f f = dipoleRadialEnergy f := by
  let D (x : X) := ((deriv (fun z => f (z,x.2)) x.1)^2 + (deriv (fun z => f (x.1,z)) x.2)^2 +
    2*(f x/x.1)^2 + 2*(f x/x.2)^2) * (radialWeight x.1 * radialWeight x.2)
  have he : mixedDensity f f =ᵐ[ν] fun x => 2 * D x := by
    filter_upwards [positive_radii] with x hx
    obtain ⟨t,s⟩ := x
    have h := dx_slice (sym_smooth hf) s t
    change deriv (fun z => f (t,z)) s = _ at h
    simp only [mixedDensity,leftMixed,Prod.swap,D,dx_slice hf,h,Function.comp_apply,radialWeight]
    field_simp [hx.1.ne',hx.2.ne']; ring
  change 2/3 * (∫ x, mixedDensity f f x ∂ν) = 4/3 * ∫ x, D x ∂ν
  rw [integral_congr_ae he, integral_const_mul]; ring

private lemma density_expand {f g : X → ℝ} (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) (x : X) :
    mixedDensity (f+g) (f+g) x = mixedDensity f f x + 2 * mixedDensity f g x + mixedDensity g g x := by
  have addDx {u v : X → ℝ} (hu : ContDiff ℝ ⊤ u) (hv : ContDiff ℝ ⊤ v) (y : X) :
      dx (u+v) y = dx u y + dx v y := by
    unfold dx
    rw [fderiv_add (hu.differentiable (by simp) y) (hv.differentiable (by simp) y)]
    rfl
  change leftMixed (f+g) (f+g) x + leftMixed ((f ∘ Prod.swap)+(g ∘ Prod.swap))
    ((f ∘ Prod.swap)+(g ∘ Prod.swap)) x.swap = _
  simp only [mixedDensity,leftMixed,addDx hf hg,addDx (sym_smooth hf) (sym_smooth hg),Pi.add_apply,Function.comp_apply]
  ring

private noncomputable def massProduct (f g : X → ℝ) (x : X) :=
  f x * g x * (radialWeight x.1 * radialWeight x.2)

private lemma mass_compact {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) (hs : HasCompactSupport g) :
    Integrable (massProduct f g) ν := by
  apply compact_integrable
  · unfold massProduct radialWeight; fun_prop
  · exact hs.mul_left.mul_right

/-- The London radial variational objective on an amplitude, with source and
Dirichlet energy in the same angular normalization. -/
noncomputable def radialLondonFunctional (f : X → ℝ) : ℝ :=
  2 * ((2/3 : ℝ) * ∫ x, massProduct (amplitude source) f x ∂ν) - dipoleRadialEnergy f

private lemma trial_source_value : (2/3 : ℝ) * (∫ x, massProduct (amplitude source) (amplitude trial) x ∂ν) =
    6313807/971504 := by
  change (2/3 : ℝ) * (∫ x, amplitude source x * amplitude trial x * _ ∂ν) = _
  rw [integral_amplitude_mul, hydrogenPair_trial_certificate.1]; norm_num

/-- The trial attains the lower endpoint of the radial variational enclosure. -/
theorem radialLondonFunctional_trial : radialLondonFunctional (amplitude trial) = 6313807/971504 := by
  unfold radialLondonFunctional
  rw [trial_source_value, trial_radial_energy]
  norm_num

/-- Uniform upper bound on the actual variational functional for every smooth
compact perturbation of the polynomial trial. No inverse operator is assumed. -/
theorem radialLondonFunctional_trial_add {g : X → ℝ} (hg : ContDiff ℝ ⊤ g) (hs : HasCompactSupport g) :
    radialLondonFunctional (amplitude trial + g) ≤
      6313807/971504 + (4/3 : ℝ) * (246989335/1858145668344) := by
  let v := amplitude trial
  let b := amplitude source
  let r := amplitude residual
  let a := (2/3 : ℝ)
  let q := (6313807/971504 : ℝ)
  have hv : ContDiff ℝ ⊤ v := amplitude_smooth trial
  have hb : ContDiff ℝ ⊤ b := amplitude_smooth source
  have hr : ContDiff ℝ ⊤ r := amplitude_smooth residual
  have sourceEq : a * (∫ x, massProduct b v x ∂ν) = q := trial_source_value
  have kineticEq : a * (∫ x, mixedDensity v v x ∂ν) = q := (diag_eq_energy hv).trans trial_radial_energy
  have residualEq : a * (∫ x, massProduct r r x ∂ν) = 246989335/1858145668344 := by
    change (2/3 : ℝ) * (∫ x, amplitude residual x * amplitude residual x * _ ∂ν) = _
    rw [integral_amplitude_mul, hydrogenPair_trial_certificate.2.2.1]; norm_num
  have integ {F : X → ℝ} {d : ℝ} (hd : d ≠ 0) (h : a * (∫ x, F x ∂ν) = d) : Integrable F ν := by
    apply Integrable.of_integral_ne_zero
    intro hz; rw [hz,mul_zero] at h; exact hd h.symm
  have hq : q ≠ 0 := by norm_num [q]
  have hrr := integ (by norm_num : (246989335/1858145668344 : ℝ) ≠ 0) residualEq
  have hbg := mass_compact hb.continuous hg.continuous hs
  have hrg := mass_compact hr.continuous hg.continuous hs
  have hgg := mass_compact hg.continuous hg.continuous hs
  have hvg := mixed_compact hv hg hs
  have weak := trial_weak_residual hg hs
  change a * (∫ x, mixedDensity v g x ∂ν) = _ at weak
  have hw : a * (∫ x, mixedDensity v g x ∂ν) =
      a * ((∫ x, massProduct b g x ∂ν) - ∫ x, massProduct r g x ∂ν) := by
    rw [weak, ← integral_sub hbg hrg]
    apply congrArg (a * ·)
    apply integral_congr_ae
    filter_upwards with x
    dsimp [massProduct,b,r]; ring
  have massEq (x : X) : pairRadialMassDensity g x = massProduct g g x := by
    unfold pairRadialMassDensity massProduct; ring
  have hl := left_compact hg hg hs
  have hright := (left_compact (sym_smooth hg) (sym_smooth hg) (sym_support hs)).swap
  have hgap := dipolePairRadialGap (hg.of_le le_top)
    (show Integrable (pairRadialMassDensity g) ν by simpa only [funext massEq] using hgg)
    (show Integrable _ ν by simpa only [left_diag hg] using hl)
    (show Integrable _ ν by
      convert hright using 1
      funext x
      exact left_diag (sym_smooth hg) x.2 x.1)
  simp_rw [massEq] at hgap
  have young : 2 * (∫ x, massProduct r g x ∂ν) ≤
      4/3 * (∫ x, massProduct r r x ∂ν) + 3/4 * (∫ x, massProduct g g x ∂ν) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hrr.const_mul (4/3)) (hgg.const_mul (3/4))]
    apply integral_mono_ae (hrg.const_mul _) ((hrr.const_mul _).add (hgg.const_mul _))
    filter_upwards with x
    have h := mul_nonneg (sq_nonneg (4*r x-3*g x)) (show 0 ≤ radialWeight x.1 * radialWeight x.2 by
      unfold radialWeight; positivity)
    dsimp only [Pi.add_apply,massProduct]; nlinarith only [h]
  have expand (x : X) : massProduct b (v+g) x = massProduct b v x + massProduct b g x := by
    dsimp [massProduct]; ring
  change 2*(a * (∫ x, massProduct b (v+g) x ∂ν)) - dipoleRadialEnergy (v+g) ≤ _
  rw [← diag_eq_energy (f := v+g) (hv.add hg)]
  unfold radialMixedForm
  simp_rw [expand, density_expand hv hg]
  have hsum := integral_add ((integ hq kineticEq).add (hvg.const_mul 2)) (mixed_compact hg hg hs)
  simp only [Pi.add_apply] at hsum
  rw [integral_add (integ hq sourceEq) hbg, hsum, integral_add (integ hq kineticEq) (hvg.const_mul 2), integral_const_mul]
  have diag := diag_eq_energy hg
  change a * (∫ x, mixedDensity g g x ∂ν) = dipoleRadialEnergy g at diag
  dsimp only [a,q] at *
  linarith only [sourceEq,kineticEq,hw,residualEq,hgap,young,diag]

/-- Enclosure of the variational supremum over smooth compact perturbations
of the trial on the radial quadrant. -/
theorem radial_variational_enclosure :
    let values := {y : ℝ | ∃ g : X → ℝ, ContDiff ℝ ⊤ g ∧ HasCompactSupport g ∧
      y = radialLondonFunctional (amplitude trial + g)}
    (6313807/971504 : ℝ) ≤ sSup values ∧ sSup values < 649918/100000 := by
  intro values
  have ht : (6313807/971504 : ℝ) ∈ values := by
    refine ⟨0, contDiff_const, HasCompactSupport.zero, ?_⟩
    rw [add_zero, radialLondonFunctional_trial]
  have bound : 6313807/971504 + (4/3 : ℝ) * (246989335/1858145668344) ∈ upperBounds values := by
    rintro y ⟨g,hg,hs,rfl⟩
    exact radialLondonFunctional_trial_add hg hs
  exact ⟨le_csSup ⟨_,bound⟩ ht, (csSup_le ⟨_,ht⟩ bound).trans_lt (by norm_num)⟩

end QM.Dispersion.HydrogenPair
