/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.GroundState.SobolevInversion

/-!
# Ground states and uniqueness for distributional inversion on the ring

## Main results

* `sobolev_density_inversion` realizes a positive unit-mass density.
* `sobolev_minimizer_iff` characterizes all normalized minimizers by a constant phase.
* `sobolev_potential_unique` identifies any representing dual potential modulo constants.
-/

noncomputable section

namespace DFT.Continuum.Torus.GroundState

open DFT.Continuum.Line.GroundState MeasureTheory Set SturmLiouville Filter Topology
open scoped InnerProductSpace

private lemma zero_iff {u : ℝ → ℝ} (hu : PositiveProfile u) {f : ℝ → ℂ} (hf : PeriodicH1 f) :
    dualEnergy (sobolevPotential hu) hf = 0 ↔
      ∃ c : ℂ, ∀ x ∈ Icc (0 : ℝ) 1, f x = u x • c := by
  let g := fun t => (u t)⁻¹ • f t
  let R := fun t => u t ^ 2 * ‖deriv g t‖ ^ 2
  obtain ⟨hR, he⟩ := sobolev_groundStateTransform hu hf
  rw [he]
  constructor
  · intro h
    have hz : R =ᵐ[vol01] 0 := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun x => mul_nonneg (sq_nonneg (u x)) (sq_nonneg ‖deriv g x‖)) hR).mp h
    change ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), R x = 0 at hz
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc, ae_restrict_iff' measurableSet_Icc] at hz
    have hg : AbsolutelyContinuousOnInterval g 0 1 := hu.invH1.1.smul hf.ac
    obtain ⟨c, hc⟩ := hg.const_of_ae_hasDerivAt_zero (by
      filter_upwards [ac_ae_deriv hg, hz] with x hd hx hmem
      have hI : x ∈ Icc (0 : ℝ) 1 := by rwa [uIcc_of_le zero_le_one] at hmem
      have hd0 : deriv g x = 0 := by simpa [R, (hu.pos hI).ne'] using hx hI
      exact hd0 ▸ hd hmem)
    refine ⟨c, fun x hx => ?_⟩
    rw [← hc x (by rwa [uIcc_of_le zero_le_one])]
    simp [g, (hu.pos hx).ne']
  · rintro ⟨c, hc⟩
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hloc : g =ᶠ[𝓝 x] fun _ => c := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      have hi := Ioo_subset_Icc_self ht
      simp [g, hc t hi, (hu.pos hi).ne']
    change u x ^ 2 * ‖deriv g x‖ ^ 2 = 0
    simp [hloc.deriv_eq]

/-- Every normalized zero-energy state differs from the prescribed orbital by a constant
of unit modulus, and every such state attains the minimum. -/
theorem sobolev_minimizer_iff {u : ℝ → ℝ} (hu : PositiveProfile u)
    (hu1 : ∫ t, u t ^ 2 ∂vol01 = 1) {f : ℝ → ℂ} (hf : PeriodicH1 f) (hn : ringMass f = 1) :
    dualEnergy (sobolevPotential hu) hf = 0 ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x ∈ Icc (0 : ℝ) 1, f x = u x • c := by
  rw [zero_iff hu hf]
  constructor
  · rintro ⟨c, hc⟩
    have he : (∫ t, ‖f t‖ ^ 2 ∂vol01) = (∫ t, u t ^ 2 ∂vol01) * ‖c‖ ^ 2 := by
      rw [← integral_mul_const]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      change ‖f x‖ ^ 2 = u x ^ 2 * ‖c‖ ^ 2
      rw [hc x (Ioo_subset_Icc_self hx), norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [integral_vol01, ← ringMass, hn, hu1, one_mul] at he
    exact ⟨c, by nlinarith [norm_nonneg c], hc⟩
  · rintro ⟨c, -, hc⟩
    exact ⟨c, hc⟩

private lemma ofReal_zero {u : ℝ → ℝ} (hu : PositiveProfile u) :
    dualEnergy (sobolevPotential hu) (ofRealH1 hu.regular hu.trace_eq) = 0 :=
  (zero_iff hu _).2 ⟨1, fun t _ => by simp [Complex.real_smul]⟩

/-- A positive, normalized periodic Sobolev density has a normalized square-root ground
state of energy zero, minimizing over the full complex periodic form domain. -/
theorem sobolev_density_inversion {ρ : ℝ → ℝ} (hρ : PositiveProfile ρ)
    (h1 : ∫ t in (0 : ℝ)..1, ρ t = 1) :
    let u := fun t => Real.sqrt (ρ t)
    let V := sobolevPotential (positiveProfile_sqrt hρ)
    ∃ hψ : PeriodicH1 (fun t => (u t : ℂ)), ringMass (fun t => (u t : ℂ)) = 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ‖(u t : ℂ)‖ ^ 2 = ρ t) ∧ dualEnergy V hψ = 0 ∧
      IsLeast {E | ∃ (f : ℝ → ℂ) (hf : PeriodicH1 f), ringMass f = 1 ∧ dualEnergy V hf = E} 0 := by
  intro u V
  have hu := positiveProfile_sqrt hρ
  have hψ := ofRealH1 hu.regular hu.trace_eq
  have hd (t) (ht : t ∈ Icc (0 : ℝ) 1) : ‖(u t : ℂ)‖ ^ 2 = ρ t := by simp [u, (hρ.pos ht).le]
  have hm : ringMass (fun t => (u t : ℂ)) = 1 := (intervalIntegral.integral_congr
    (by simpa only [EqOn, uIcc_of_le zero_le_one] using hd)).trans h1
  refine ⟨hψ, hm, hd, ofReal_zero hu, ⟨_, hψ, hm, ofReal_zero hu⟩, ?_⟩
  rintro E ⟨f, hf, -, rfl⟩
  rw [(sobolev_groundStateTransform hu hf).2]
  exact integral_nonneg fun x => by positivity

private lemma real_mass {g : ℝ → ℝ} (hg : H1N g) :
    ringMass (fun x => (g x : ℂ)) = nrmE (toE hg) := by
  rw [← nrm_eq hg, integral_vol01]
  simp [ringMass]

private lemma real_energy {W : RingDual} {w : PotH}
    (hw : ∀ a : periodicSpace, w a.val = W a) {g : ℝ → ℝ} (hg : H1N g) (ht : g 1 = g 0) :
    dualEnergy W (ofRealH1 hg ht) = QE w (toE hg) := by
  rw [← QH_eq, QH, dualEnergy, ← hw, integral_congr_ae (ofReal_kinetic hg)]
  congr 2
  apply eq_of_fnE
  intro x hx
  rw [orbitalDensity_eval _ hx, sqE, fnE_toE _ hx]
  simp [pow_two]

private lemma periodic_first_variation (w : PotH) {A : ℝ} {e : H1E} (he : e ∈ periodicSpace)
    (hn : nrmE e = 1) (hE : QE w e = A)
    (hmin : ∀ a ∈ periodicSpace, nrmE a = 1 → A ≤ QE w a) (k : H1E) (hk : k ∈ periodicSpace) :
    inner ℝ e.snd k.snd + w (dE2 e k) = A * ∫ t, fnE e t * fnE k t ∂vol01 := by
  have ray (a : H1E) (ha : a ∈ periodicSpace) : A * nrmE a ≤ QE w a := by
    apply mul_le_of_forall_sq_mul (nrmE_nonneg a)
    · intro hz
      have hb := QE_ge w a
      rw [hz, mul_zero, sub_zero] at hb
      linarith [sq_nonneg ‖a.snd‖]
    · intro c hc
      simpa only [QE_smul] using hmin (c • a) (periodicSpace.smul_mem c ha) (by rwa [nrmE_smul])
  apply eq_of_forall_quad_le (q := QE w k) (n := nrmE k)
  intro s
  simpa only [nrmE_add, QE_add, hn, hE] using
    ray (e + s • k) (periodicSpace.add_mem he (periodicSpace.smul_mem s hk))

/-- Any periodic dual potential admitting a normalized minimizing state of the given
density equals its inverse potential plus the ground energy times the integral. -/
theorem sobolev_potential_unique {ρ : ℝ → ℝ} (hρ : PositiveProfile ρ)
    (h1 : ∫ t in (0 : ℝ)..1, ρ t = 1) (W : RingDual) {f : ℝ → ℂ} (hf : PeriodicH1 f)
    (hn : ringMass f = 1) (hd : ∀ x ∈ Icc (0 : ℝ) 1, ‖f x‖ ^ 2 = ρ x)
    (hmin : ∀ (g : ℝ → ℂ) (hg : PeriodicH1 g), ringMass g = 1 → dualEnergy W hf ≤ dualEnergy W hg)
    {q : ℝ → ℝ} (hq : H1N q) (ht : q 1 = q 0) :
    W (periodicRep hq ht) = sobolevPotential (positiveProfile_sqrt hρ) (periodicRep hq ht)
      + dualEnergy W hf * ∫ x, q x ∂vol01 := by
  let u := fun x => Real.sqrt (ρ x)
  have hu : PositiveProfile u := positiveProfile_sqrt hρ
  obtain ⟨hψ, hm, hdψ, hzero, hl⟩ := sobolev_density_inversion hρ h1
  have hden : orbitalDensity hf = orbitalDensity hψ := by
    apply Subtype.ext
    apply eq_of_fnE
    intro x hx
    rw [orbitalDensity_eval _ hx, orbitalDensity_eval _ hx, hd x hx, hdψ x hx]
  have hE : dualEnergy W hψ = dualEnergy W hf := by
    have hW := hmin _ hψ hm
    have hV := hl.2 (show dualEnergy (sobolevPotential hu) hf ∈ _ from ⟨f, hf, hn, rfl⟩)
    change 0 ≤ dualEnergy (sobolevPotential hu) hf at hV
    unfold dualEnergy at hW hV hzero ⊢
    rw [hden] at hW hV ⊢
    change _ + sobolevPotential hu (orbitalDensity hψ) = 0 at hzero
    linarith
  obtain ⟨w, hw, -⟩ := exists_extension_norm_eq periodicSpace W
  let e := toE hu.regular
  have he : e ∈ periodicSpace := (periodicRep hu.regular hu.trace_eq).property
  have hnorm : nrmE e = 1 := (real_mass hu.regular).symm.trans hm
  have hval : QE w e = dualEnergy W hf := (real_energy hw hu.regular hu.trace_eq).symm.trans hE
  have hcomp (a : H1E) (ha : a ∈ periodicSpace) (han : nrmE a = 1) : dualEnergy W hf ≤ QE w a := by
    have hg := ofRealH1 (h1N_fnE a) ((periodic_iff a).mp ha)
    have hm' : ringMass (fun x => (fnE a x : ℂ)) = 1 := by simpa [real_mass (h1N_fnE a)] using han
    have h := hmin _ hg hm'
    rwa [real_energy hw (h1N_fnE a) ((periodic_iff a).mp ha), toE_fnE] at h
  let k := toE (hq.mul hu.invH1)
  have hkt : q 1 * (u 1)⁻¹ = q 0 * (u 0)⁻¹ := by rw [ht, hu.trace_eq]
  have hk : k ∈ periodicSpace := (periodicRep (hq.mul hu.invH1) hkt).property
  have hel := periodic_first_variation w he hnorm hval hcomp k hk
  have hprod (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : fnE e x * fnE k x = q x := by
    dsimp only [e, k]
    rw [fnE_toE _ hx, fnE_toE _ hx]
    field_simp [(hu.pos hx).ne']
  have hpot : dE2 e k = toE hq := eq_of_fnE fun x hx => by
    rw [fnE_dE2 _ _ hx, hprod x hx, fnE_toE hq hx]
  have hint : (∫ x, fnE e x * fnE k x ∂vol01) = ∫ x, q x ∂vol01 :=
    setIntegral_congr_fun measurableSet_Ioo fun x hx => hprod x (Ioo_subset_Icc_self hx)
  have hkin : inner ℝ e.snd k.snd = -sobolevPotential hu (periodicRep hq ht) := by
    rw [sobolevPotential_pair, neg_neg]
    exact inner_dN hu.regular (hq.mul hu.invH1)
  rw [hpot, hint, hkin, show w (toE hq) = W (periodicRep hq ht) from hw (periodicRep hq ht)] at hel
  change _ = sobolevPotential hu _ + _
  linarith

end DFT.Continuum.Torus.GroundState
