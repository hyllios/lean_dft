/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# One-particle density inversion on the unit ring

Periodic H¹ states are represented on one period by absolutely continuous functions
with matching endpoint values and square-integrable derivative. The trial states
are complex, and the potential is real.

## Main results

* `groundStateTransform` gives the energy as the weighted Dirichlet integral of
  the ratio to a positive periodic orbital.
* `density_inversion` realizes a positive normalized C² density at ground energy zero.
* `potential_eq_of_ground_density` identifies the potential up to an additive constant.
-/

public section

namespace DFT.Continuum.Torus.GroundState

open MeasureTheory Set Function Filter
open scoped Interval InnerProductSpace Topology

/-- One-period representatives of the complex periodic H¹ form domain. -/
structure PeriodicH1 (f : ℝ → ℂ) : Prop where
  ac : AbsolutelyContinuousOnInterval f 0 1
  trace_eq : f 1 = f 0
  kinetic : IntervalIntegrable (fun x ↦ ‖deriv f x‖ ^ 2) volume 0 1

/-- Schrödinger quadratic form over one period, with kinetic operator `-∂²`. -/
noncomputable def ringEnergy (v : ℝ → ℝ) (f : ℝ → ℂ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ‖deriv f x‖ ^ 2 + v x * ‖f x‖ ^ 2

/-- The potential for which the positive orbital `u` has energy zero. -/
noncomputable def inversePotential (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (deriv u) x / u x

private theorem periodic_deriv {u : ℝ → ℝ} (h : Periodic u 1) : Periodic (deriv u) 1 := by
  intro x
  rw [← deriv_comp_add_const, show (fun t ↦ u (t + 1)) = u from funext h]

/-- Complex absolutely continuous paths have their classical derivative almost everywhere. -/
theorem ac_ae_deriv {g : ℝ → ℂ} (hg : AbsolutelyContinuousOnInterval g 0 1) :
    ∀ᵐ x, x ∈ uIcc (0 : ℝ) 1 → HasDerivAt g (deriv g x) x := by
  have hr := Complex.reCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hg
  have hi := Complex.imCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hg
  filter_upwards [hr.ae_differentiableAt, hi.ae_differentiableAt] with x hx hy hmem
  have hd := ((hx hmem).hasDerivAt.ofReal_comp).add
    (((hy hmem).hasDerivAt.ofReal_comp).mul_const Complex.I)
  have he : (fun t ↦ ((g t).re : ℂ) + (g t).im * Complex.I) = g :=
    funext fun _ ↦ Complex.re_add_im _
  change HasDerivAt (fun t ↦ ((g t).re : ℂ) + (g t).im * Complex.I) _ x at hd
  rw [he] at hd
  exact hd.differentiableAt.hasDerivAt

private theorem quotient_ac {u : ℝ → ℝ} {f : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hp : ∀ x, 0 < u x) (hf : PeriodicH1 f) :
    AbsolutelyContinuousOnInterval (fun x ↦ (u x)⁻¹ • f x) 0 1 := by
  have hi : ContDiff ℝ 1 (fun x ↦ (u x)⁻¹) :=
    (hu.of_le (by decide)).inv (fun x ↦ (hp x).ne')
  exact hi.contDiffOn.absolutelyContinuousOnInterval.smul hf.ac

private theorem transform_integral {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (hp : ∀ x, 0 < u x) (hper : Periodic u 1) {f : ℝ → ℂ} (hf : PeriodicH1 f) :
    let g := fun x ↦ (u x)⁻¹ • f x
    let R := fun x ↦ u x ^ 2 * ‖deriv g x‖ ^ 2
    IntervalIntegrable R volume 0 1 ∧
      ringEnergy (inversePotential u) f = ∫ x in (0 : ℝ)..1, R x := by
  let g := fun x ↦ (u x)⁻¹ • f x
  let R := fun x ↦ u x ^ 2 * ‖deriv g x‖ ^ 2
  let F := fun x ↦ u x * deriv u x * ‖g x‖ ^ 2
  let e := fun x ↦ ‖deriv f x‖ ^ 2 + inversePotential u x * ‖f x‖ ^ 2
  have hfac : (fun x ↦ u x • g x) = f := by funext x; simp [g, (hp x).ne']
  have hd : ContDiff ℝ 1 (deriv u) := hu.deriv'
  have hu₁ : ContDiff ℝ 1 u := hu.of_le (by decide)
  have hg := quotient_ac hu hp hf
  have hnorm : AbsolutelyContinuousOnInterval (fun x ↦ ‖g x‖) 0 1 :=
    lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hg
  have hF : AbsolutelyContinuousOnInterval F 0 1 := by
    exact ((hu₁.mul hd).contDiffOn.absolutelyContinuousOnInterval).mul
      (by simpa only [pow_two] using hnorm.fun_mul hnorm)
  have he : IntervalIntegrable e volume 0 1 := hf.kinetic.add
    (((hd.continuous_deriv_one.div hu.continuous (fun x ↦ (hp x).ne')).continuousOn.mul
      (hf.ac.continuousOn.norm.pow 2)).intervalIntegrable)
  have heq : ∀ᵐ x, x ∈ uIcc (0 : ℝ) 1 → e x - deriv F x = R x := by
    filter_upwards [ac_ae_deriv hg] with x hx hmem
    have dg : HasDerivAt g (deriv g x) x := hx hmem
    have du := (hu₁.differentiable one_ne_zero x).hasDerivAt
    have ddu := (hd.differentiable one_ne_zero x).hasDerivAt
    have df := du.fun_smul dg
    rw [hfac] at df
    have dF := (du.mul ddu).mul dg.norm_sq
    change HasDerivAt F _ x at dF
    dsimp only [e, R, inversePotential]
    rw [df.deriv, dF.deriv, ← congrFun hfac x, norm_add_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm (deriv g x) (g x), Pi.mul_apply]
    field_simp [(hp x).ne']
    ring
  have hae : (fun x ↦ e x - deriv F x) =ᵐ[volume.restrict (Ι (0 : ℝ) 1)] R :=
    (ae_restrict_iff' measurableSet_uIoc).2 (heq.mono fun _ h hmem ↦ h (uIoc_subset_uIcc hmem))
  have hboundary : F 1 = F 0 := by simp only [F, g, hper.eq, (periodic_deriv hper).eq, hf.trace_eq]
  refine ⟨(he.sub hF.intervalIntegrable_deriv).congr_ae hae, ?_⟩
  change (∫ x in (0 : ℝ)..1, e x) = _
  rw [← intervalIntegral.integral_congr_ae_restrict hae,
    intervalIntegral.integral_sub he hF.intervalIntegrable_deriv,
    hF.integral_deriv_eq_sub, hboundary, sub_self, sub_zero]

/-- Periodic ground-state transform on the full complex form domain. -/
theorem groundStateTransform {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (hp : ∀ x, 0 < u x) (hper : Periodic u 1) {f : ℝ → ℂ} (hf : PeriodicH1 f) :
    ringEnergy (inversePotential u) f =
      ∫ x in (0 : ℝ)..1, u x ^ 2 * ‖deriv (fun t ↦ (u t)⁻¹ • f t) x‖ ^ 2 :=
  (transform_integral hu hp hper hf).2

/-- Equality in the transform characterizes the entire ground space on one period. -/
theorem ringEnergy_eq_zero_iff {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (hp : ∀ x, 0 < u x) (hper : Periodic u 1) {f : ℝ → ℂ} (hf : PeriodicH1 f) :
    ringEnergy (inversePotential u) f = 0 ↔
      ∃ c : ℂ, ∀ x ∈ Icc (0 : ℝ) 1, f x = u x • c := by
  let g := fun x ↦ (u x)⁻¹ • f x
  let R := fun x ↦ u x ^ 2 * ‖deriv g x‖ ^ 2
  obtain ⟨hR, he⟩ := transform_integral hu hp hper hf
  change ringEnergy _ f = ∫ x in (0 : ℝ)..1, R x at he
  rw [he]
  constructor
  · intro hzero
    have hvan := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one
      (f := R) (ae_of_all _ fun x ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) hR).mp hzero
    change ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1), R x = 0 at hvan
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc, ae_restrict_iff' measurableSet_Icc] at hvan
    have hg := quotient_ac hu hp hf
    obtain ⟨c, hc⟩ := hg.const_of_ae_hasDerivAt_zero (by
      filter_upwards [ac_ae_deriv hg, hvan] with x hd hx hmem
      have h := hx (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hmem)
      change u x ^ 2 * ‖deriv g x‖ ^ 2 = 0 at h
      have hz : deriv g x = 0 := by simpa [(hp x).ne'] using h
      exact hz ▸ hd hmem)
    refine ⟨c, fun x hx ↦ ?_⟩
    rw [← hc x (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hx)]
    simp [(hp x).ne']
  · rintro ⟨c, hc⟩
    calc
      _ = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
        intro x hx
        have hloc : g =ᶠ[𝓝 x] fun _ ↦ c := by
          filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
          simp [g, hc t (Ioo_subset_Icc_self ht), (hp t).ne']
        simp [R, hloc.deriv_eq]
      _ = 0 := by simp

/-- Squared L² norm on the unit ring. -/
noncomputable def ringMass (f : ℝ → ℂ) : ℝ := ∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2

/-- Inverting a normalized positive C² density produces a continuous periodic
potential, a normalized zero-energy eigenfunction and an attained variational minimum. -/
theorem density_inversion {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ) (hpos : ∀ x, 0 < ρ x)
    (hper : Periodic ρ 1) (hmass : ∫ x in (0 : ℝ)..1, ρ x = 1) :
    let u := fun x ↦ Real.sqrt (ρ x)
    let ψ := fun x ↦ (u x : ℂ)
    let v := inversePotential u
    Continuous v ∧ Periodic v 1 ∧ (∀ x, -deriv (deriv u) x + v x * u x = 0) ∧
      PeriodicH1 ψ ∧ ringMass ψ = 1 ∧ (∀ x, ‖ψ x‖ ^ 2 = ρ x) ∧ ringEnergy v ψ = 0 ∧
      IsLeast {E | ∃ f, PeriodicH1 f ∧ ringMass f = 1 ∧ ringEnergy v f = E} 0 := by
  let u := fun x ↦ Real.sqrt (ρ x)
  let ψ := fun x ↦ (u x : ℂ)
  have hu : ContDiff ℝ 2 u := hρ.sqrt fun x ↦ (hpos x).ne'
  have hp : ∀ x, 0 < u x := fun x ↦ Real.sqrt_pos.2 (hpos x)
  have hpu : Periodic u 1 := hper.comp Real.sqrt
  have hd : ContDiff ℝ 1 (deriv u) := hu.deriv'
  have hc : ContDiff ℝ 1 ψ := Complex.ofRealCLM.contDiff.comp (hu.of_le (by decide))
  have hψ : PeriodicH1 ψ := ⟨hc.contDiffOn.absolutelyContinuousOnInterval,
    congrArg Complex.ofReal hpu.eq, (hc.continuous_deriv_one.norm.pow 2).intervalIntegrable _ _⟩
  have hden (x) : ‖ψ x‖ ^ 2 = ρ x := by simp [ψ, u, (hpos x).le]
  have hm : ringMass ψ = 1 := by simpa only [ringMass, hden] using hmass
  have he : ringEnergy (inversePotential u) ψ = 0 :=
    (ringEnergy_eq_zero_iff hu hp hpu hψ).2 ⟨1, fun x _ ↦ by simp [ψ, Complex.real_smul]⟩
  refine ⟨hd.continuous_deriv_one.div hu.continuous (fun x ↦ (hp x).ne'),
    (periodic_deriv (periodic_deriv hpu)).div hpu, fun x ↦ ?_, hψ, hm, hden, he,
    ⟨⟨ψ, hψ, hm, he⟩, ?_⟩⟩
  · change -deriv (deriv u) x + deriv (deriv u) x / u x * u x = 0
    rw [div_mul_cancel₀ _ (hp x).ne', neg_add_cancel]
  · rintro E ⟨f, hf, _, rfl⟩
    rw [groundStateTransform hu hp hpu hf]
    exact intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ by positivity

/-- All normalized ground states of the inverse potential have the prescribed density. -/
theorem density_of_zero_energy {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ) (hp : ∀ x, 0 < ρ x)
    (hper : Periodic ρ 1) (hρmass : ∫ x in (0 : ℝ)..1, ρ x = 1)
    {f : ℝ → ℂ} (hf : PeriodicH1 f) (hm : ringMass f = 1)
    (he : ringEnergy (inversePotential (fun x ↦ Real.sqrt (ρ x))) f = 0) :
    ∀ x ∈ Icc (0 : ℝ) 1, ‖f x‖ ^ 2 = ρ x := by
  obtain ⟨c, hc⟩ := (ringEnergy_eq_zero_iff (hρ.sqrt fun x ↦ (hp x).ne')
    (fun x ↦ Real.sqrt_pos.2 (hp x)) (hper.comp Real.sqrt) hf).mp he
  have hden (x) (hx : x ∈ Icc (0 : ℝ) 1) : ‖f x‖ ^ 2 = ρ x * ‖c‖ ^ 2 := by
    rw [hc x hx, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hp x).le]
  have hm' : ringMass f = ‖c‖ ^ 2 := calc
    _ = ∫ x in (0 : ℝ)..1, ρ x * ‖c‖ ^ 2 := intervalIntegral.integral_congr
      (by simpa only [EqOn, uIcc_of_le zero_le_one] using hden)
    _ = ‖c‖ ^ 2 := by rw [intervalIntegral.integral_mul_const, hρmass, one_mul]
  intro x hx
  rw [hden x hx, ← hm', hm, mul_one]

/-- A continuous potential with a periodic classical ground eigenstate of the given
density differs from the inverse potential by the ground eigenvalue. -/
theorem potential_eq_of_ground_density {ρ w : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ)
    (hp : ∀ x, 0 < ρ x) (hper : Periodic ρ 1) (hmass : ∫ x in (0 : ℝ)..1, ρ x = 1)
    (hw : Continuous w) {f : ℝ → ℂ} (hf : PeriodicH1 f) (hpf : Periodic f 1)
    (hden : ∀ x, ‖f x‖ ^ 2 = ρ x)
    (hmin : ∀ g, PeriodicH1 g → ringMass g = 1 → ringEnergy w f ≤ ringEnergy w g)
    {E : ℝ} (heig : ∀ x, -deriv (deriv f) x + w x • f x = E • f x) :
    ∀ x, w x = inversePotential (fun t ↦ Real.sqrt (ρ t)) x + E := by
  let u := fun x ↦ Real.sqrt (ρ x)
  let ψ := fun x ↦ (u x : ℂ)
  let v := inversePotential u
  have hu : ContDiff ℝ 2 u := hρ.sqrt fun x ↦ (hp x).ne'
  have hpos : ∀ x, 0 < u x := fun x ↦ Real.sqrt_pos.2 (hp x)
  have hpu : Periodic u 1 := hper.comp Real.sqrt
  obtain ⟨hv, _, _, hψ, hmψ, hρψ, heψ, _⟩ := density_inversion hρ hp hper hmass
  have split (V : ℝ → ℝ) (hV : Continuous V) (g : ℝ → ℂ) (hg : PeriodicH1 g)
      (hd : ∀ x, ‖g x‖ ^ 2 = ρ x) :
      ringEnergy V g = (∫ x in (0 : ℝ)..1, ‖deriv g x‖ ^ 2) + ∫ x in (0 : ℝ)..1, V x * ρ x := by
    simp only [ringEnergy, hd]
    exact intervalIntegral.integral_add hg.kinetic ((hV.mul hρ.continuous).intervalIntegrable _ _)
  have hcomp := hmin ψ hψ hmψ
  change ringEnergy v ψ = 0 at heψ
  rw [split w hw f hf hden, split w hw ψ hψ hρψ] at hcomp
  have hnonneg : 0 ≤ ringEnergy v f := by
    rw [groundStateTransform hu hpos hpu hf]
    exact intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ by positivity
  have hef : ringEnergy v f = 0 := by
    rw [split v hv f hf hden] at hnonneg ⊢
    rw [split v hv ψ hψ hρψ] at heψ
    linarith
  obtain ⟨c, hc⟩ := (ringEnergy_eq_zero_iff hu hpos hpu hf).mp hef
  have hglobal : f = fun x ↦ u x • c := by
    funext x
    have h := hc (Int.fract x) ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have shift {α : Type} {q : ℝ → α} (hq : Periodic q 1) : q (Int.fract x) = q x := by
      simpa only [Int.fract, mul_one] using hq.sub_int_mul_eq (x := x) ⌊x⌋
    simpa only [shift hpf, shift hpu] using h
  have hc0 : c ≠ 0 := by
    intro hz
    have h := hden 0
    simp [hglobal, hz] at h
    linarith [hp 0]
  have du := hu.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)
  have hd : ContDiff ℝ 1 (deriv u) := hu.deriv'
  have df : deriv f = fun x ↦ deriv u x • c := by
    rw [hglobal]
    exact funext fun x ↦ ((du x).hasDerivAt.smul_const c).deriv
  intro x
  have h := heig x
  rw [df, ((hd.differentiable one_ne_zero x).hasDerivAt.smul_const c).deriv, hglobal] at h
  change -(deriv (deriv u) x • c) + w x • (u x • c) = E • (u x • c) at h
  rw [← neg_smul, smul_smul, smul_smul, ← add_smul] at h
  have hscalar : -deriv (deriv u) x + w x * u x = E * u x := by
    apply sub_eq_zero.mp
    apply (smul_eq_zero.mp ?_).resolve_right hc0
    rw [sub_smul, h, sub_self]
  change w x = deriv (deriv u) x / u x + E
  field_simp [(hpos x).ne']
  linarith

end DFT.Continuum.Torus.GroundState
