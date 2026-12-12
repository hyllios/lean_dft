/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.Channels.LondonFlux
import QM.Dispersion.Channels.ContinuumLondon
import QM.Dispersion.Channels.FluxIntegration

/-!
# Weak source equation for the polynomial London flux

Slicing in the selected electron position reduces the Cartesian field to the
regular one-centre flux. Both slices use the same polynomial certificate.
-/

namespace QM.Dispersion
open QM.Schrodinger QM.Schrodinger.HVZ QM.Schrodinger.Kato QuantumMechanics
open MeasureTheory Set Real Filter HydrogenPair SpaceDHilbertSpace SchwartzMap
open scoped RealInnerProductSpace
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "X" => Space (2*3)
local notation "e" i => EuclideanSpace.single i (1 : ℝ)

/-- Order the pair with the selected electron in its original slot. -/
private def orderedPair {α : Type*} (first : Bool) (x y : α) : α × α :=
  if first then (x,y) else (y,x)

private noncomputable def profile (i : Bool) (s : ℝ) (p : Poly) (t : ℝ) : ℝ :=
  amplitude p (orderedPair i t s)

private lemma profile_smooth (i : Bool) (s : ℝ) (p : Poly) : ContDiff ℝ ⊤ (profile i s p) := by
  cases i
  · exact (amplitude_smooth p).comp (contDiff_const.prodMk contDiff_id)
  · exact (amplitude_smooth p).comp (contDiff_id.prodMk contDiff_const)

private lemma trial_profile (i : Bool) (s : ℝ) :
    profile i s trial = fun t => t*profile i s (trialRadialQuotient i) t := by
  funext t
  cases i
  · exact (trialRadialQuotient_spec s t).2
  · exact (trialRadialQuotient_spec t s).1

private lemma radial_profile (i : Bool) (t s : ℝ) :
    londonRadialAmplitude i (orderedPair i t s) = 2*deriv (profile i s trial) t := by
  have hf := (amplitude_smooth trial).differentiable (by simp)
  cases i
  · have d := (hf (s,t)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
    exact congrArg (2*·) d.deriv.symm
  · have d := (hf (t,s)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t s))
    exact congrArg (2*·) d.deriv.symm

private lemma tangent_profile (i : Bool) (t s : ℝ) :
    londonTangentAmplitude i (orderedPair i t s) =
      2*profile i s trial t/t+t*profile i s residual t/4 := by cases i <;> rfl

private noncomputable def axisVector (n y : E) : E :=
  let v := ‖y‖⁻¹ • y
  v - (3*⟪n,v⟫) • n

private noncomputable def waveWeight (x y : E) : ℝ := Real.exp (-‖x‖)*Real.exp (-‖y‖)/Real.pi

private noncomputable def electronFlux (i : Bool) (n x y : E) : E :=
  let z := orderedPair i x y
  if i then londonFluxLeft n z else londonFluxRight n z

private theorem electron_shell (i : Bool) (n x y : E) :
    electronFlux i n x y =
      dipoleShellVector n (‖x‖⁻¹ • x) (‖y‖⁻¹ • y)
        (londonRadialAmplitude i (orderedPair i (2*‖x‖) (2*‖y‖)))
        (londonTangentAmplitude i (orderedPair i (2*‖x‖) (2*‖y‖))) := by
  cases i <;> rfl

/-- At nonzero radius, the Cartesian certificate agrees with the regular
representative for the selected electron. -/
private theorem electron_regular (i : Bool) (n x y : E) (hx : x ≠ 0) :
    waveWeight x y • electronFlux i n x y =
      (Real.exp (-‖y‖)/Real.pi) • atomicDipoleFlux (axisVector n y)
        (profile i (2*‖y‖) (trialRadialQuotient i)) (profile i (2*‖y‖) residual) x := by
  let P := profile i (2*‖y‖) (trialRadialQuotient i)
  have dP := (profile_smooth i (2*‖y‖) (trialRadialQuotient i)).differentiable (by simp) (2*‖x‖)
  rw [electron_shell,radial_profile,tangent_profile,trial_profile]
  change waveWeight x y • dipoleShellVector n _ _ (2*deriv (fun t => t*P t) (2*‖x‖)) _ = _
  rw [deriv_fun_mul (c := fun t : ℝ => t) differentiableAt_fun_id dP]
  ext j
  simp only [waveWeight,dipoleShellVector,atomicDipoleFlux,axisVector,dipoleRadialProjection,
    PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,real_inner_smul_right,deriv_id'']
  field_simp [norm_ne_zero_iff.mpr hx,Real.pi_ne_zero]
  ring

/-- For either electron and every fixed spectator, the weak equation
holds for all compact C¹ tests of the selected position. -/
theorem londonFlux_slice_weak (i : Bool) (n y : E) (φ : E → ℝ)
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    (∫ x, ∑ j, (waveWeight x y • electronFlux i n x y) j *
      ((x j/‖x‖)*φ x + fderiv ℝ φ x (e j))) =
    ∫ x, (Real.exp (-‖y‖)/Real.pi)*dipoleFluxAction (axisVector n y) x
      (profile i (2*‖y‖) trial) (profile i (2*‖y‖) residual)*φ x := by
  let P := profile i (2*‖y‖) (trialRadialQuotient i)
  let H := profile i (2*‖y‖) residual
  let c := Real.exp (-‖y‖)/Real.pi
  let W := atomicDipoleFlux (axisVector n y) P H
  have l : (∫ x, ∑ j, (waveWeight x y • electronFlux i n x y) j *
      ((x j/‖x‖)*φ x + fderiv ℝ φ x (e j))) =
      c*(∫ x, ∑ j, W x j *((x j/‖x‖)*φ x + fderiv ℝ φ x (e j))) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Measure.ae_ne (volume : Measure E) (0:E)] with x hx
    rw [electron_regular i n x y hx,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change (c*W x j)*_ = c*(W x j*_)
    ring
  rw [l,trial_profile]
  have hw := atomicDipoleFlux_weak (axisVector n y) (profile_smooth i (2*‖y‖) (trialRadialQuotient i)) (profile_smooth i (2*‖y‖) residual) φ hφ hc
  change c*(∫ x, ∑ j, W x j * _) = _
  rw [show (∫ x, ∑ j, W x j *((x j/‖x‖)*φ x + fderiv ℝ φ x (e j))) = _ from hw,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  dsimp only [c]
  ring

/-- The centrifugal singularity cancels on profiles vanishing linearly. -/
private theorem radialOp_regular {P : ℝ → ℝ} (hP : ContDiff ℝ ⊤ P) {t : ℝ} (ht : t ≠ 0) :
    dipoleRadialOp (fun u => u*P u) t =
      -2*(t*deriv (deriv P) t + (4-t)*deriv P t - P t) := by
  have hp := hP.differentiable (by simp)
  have hd := (hP.deriv' (n := ⊤)).differentiable (by simp)
  have de : deriv (fun u => u*P u) = fun u => P u + u*deriv P u := by
    funext u
    rw [deriv_fun_mul differentiableAt_fun_id (hp u),deriv_id'',one_mul]
  unfold dipoleRadialOp
  have second := (hp t).hasDerivAt.add ((hasDerivAt_id t).mul (hd t).hasDerivAt)
  have d2 : deriv (fun u => P u + u*deriv P u) t =
      deriv P t + (1*deriv P t + t*deriv (deriv P) t) := second.deriv
  rw [de,d2]

  field_simp [ht]
  ring

private noncomputable def axisDirection (i : Bool) : ℝ × ℝ := orderedPair i 1 0

private noncomputable def partialAmplitude (i : Bool) (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  fderiv ℝ f z (axisDirection i)

private lemma partial_smooth (i : Bool) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (partialAmplitude i f) :=
  (hf.fderiv_right (m := ⊤) (by simp)).clm_apply contDiff_const

private lemma slice_derivative (i : Bool) {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (s : ℝ) :
    deriv (fun t => f (orderedPair i t s)) = fun t => partialAmplitude i f (orderedPair i t s) := by
  funext t
  cases i
  · exact ((hf (s,t)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))).deriv
  · exact ((hf (t,s)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t s))).deriv

/-- Continuous extension of the radial source multiplier for either electron. -/
private noncomputable def radialMultiplier (i : Bool) (t s : ℝ) : ℝ :=
  let f := amplitude (trialRadialQuotient i)
  let d := partialAmplitude i f
  let z := orderedPair i t s
  (-4:ℝ)*(t*partialAmplitude i d z + (4-t)*d z-f z) + amplitude residual z

private lemma radialMultiplier_continuous (i : Bool) :
    Continuous (fun z : ℝ × ℝ => radialMultiplier i z.1 z.2) := by
  have hz : Continuous (fun z : ℝ × ℝ => orderedPair i z.1 z.2) := by
    cases i
    · exact continuous_snd.prodMk continuous_fst
    · exact continuous_id
  have hf := amplitude_smooth (trialRadialQuotient i)
  have hd := partial_smooth i hf
  unfold radialMultiplier
  exact (continuous_const.mul (((continuous_fst.mul ((partial_smooth i hd).continuous.comp hz)).add
    ((continuous_const.sub continuous_fst).mul (hd.continuous.comp hz))).sub (hf.continuous.comp hz))).add
      ((amplitude_smooth residual).continuous.comp hz)

private lemma radialMultiplier_eq (i : Bool) (s : ℝ) {t : ℝ} (ht : t ≠ 0) :
    2*dipoleRadialOp (profile i s trial) t + profile i s residual t = radialMultiplier i t s := by
  rw [trial_profile,radialOp_regular (profile_smooth i s _) ht]
  dsimp only [profile,radialMultiplier]
  have hf := amplitude_smooth (trialRadialQuotient i)
  have d1 : deriv (profile i s (trialRadialQuotient i)) =
      fun t => partialAmplitude i (amplitude (trialRadialQuotient i)) (orderedPair i t s) :=
    slice_derivative i (hf.differentiable (by simp)) s
  rw [d1,
    slice_derivative i ((partial_smooth i hf).differentiable (by simp))]
  ring

private noncomputable def direction (x : E) : E := ‖x‖⁻¹ • x

private lemma direction_bound (x : E) : ‖direction x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx,direction]
  · simp [direction,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private noncomputable def weakSource (i : Bool) (n x y : E) : ℝ :=
  ⟪axisVector n y,direction x⟫ * (waveWeight x y * radialMultiplier i (2*‖x‖) (2*‖y‖))

private lemma weakSource_eq (i : Bool) (n x y : E) (hx : x ≠ 0) :
    (Real.exp (-‖y‖)/Real.pi) * dipoleFluxAction (axisVector n y) x
      (profile i (2*‖y‖) trial) (profile i (2*‖y‖) residual) = weakSource i n x y := by
  have hv := profile_smooth i (2*‖y‖) trial
  have hh := profile_smooth i (2*‖y‖) residual
  rw [dipole_trial_flux_action _ _ hx (hv.differentiable (by simp) _)
    ((hv.deriv' (n := ⊤)).differentiable (by simp) _) (hh.differentiable (by simp) _),
    radialMultiplier_eq i _ (mul_ne_zero (by norm_num) (norm_ne_zero_iff.mpr hx))]
  simp only [weakSource,direction,waveWeight,real_inner_smul_right]
  ring

private lemma weakSource_integrable (i : Bool) {n : E} (hn : ‖n‖=1) (φ : E × E → ℝ)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun z : E × E => weakSource i n z.1 z.2 * φ z) := by
  let A (z : E × E) := ⟪axisVector n z.2,direction z.1⟫
  let g (z : E × E) := waveWeight z.1 z.2 * radialMultiplier i (2*‖z.1‖) (2*‖z.2‖)
  have hg : Continuous g := by
    have hw : Continuous (fun z : E × E => waveWeight z.1 z.2) := by unfold waveWeight; fun_prop
    have hz : Continuous (fun z : E × E => (2*‖z.1‖,2*‖z.2‖)) := by fun_prop
    change Continuous ((fun z : E × E => waveWeight z.1 z.2) *
      ((fun z : ℝ × ℝ => radialMultiplier i z.1 z.2) ∘ fun z : E × E => (2*‖z.1‖,2*‖z.2‖)))
    exact hw.mul ((radialMultiplier_continuous i).comp hz)
  have ma : Measurable A := by unfold A axisVector direction; fun_prop
  have ba (z : E × E) : |A z| ≤ 4 := by
    have dn := direction_bound z.2
    have inn := abs_real_inner_le_norm n (direction z.2)
    rw [hn,one_mul] at inn
    have ax := norm_sub_le (direction z.2) ((3*⟪n,direction z.2⟫) • n)
    rw [norm_smul,hn,mul_one,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)] at ax
    have ax4 : ‖axisVector n z.2‖ ≤ 4 := by change ‖direction z.2 - (3*⟪n,direction z.2⟫) • n‖ ≤ 4; linarith
    exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul ax4 (direction_bound z.1) (norm_nonneg _) (by norm_num)).trans_eq (mul_one _))
  have hi : Integrable (fun z => g z * φ z) volume :=
    (hg.mul hφ).integrable_of_hasCompactSupport hc.mul_left
  apply (hi.norm.const_mul 4).mono' ((ma.mul hg.measurable).mul hφ.measurable).aestronglyMeasurable
  filter_upwards with z
  change ‖A z*g z*φ z‖ ≤ 4*‖g z*φ z‖
  rw [mul_assoc,norm_mul,Real.norm_eq_abs (A z)]
  exact mul_le_mul_of_nonneg_right (ba z) (norm_nonneg _)

private lemma weakSource_sum (n x y : E) (hx : x ≠ 0) (hy : y ≠ 0) :
    weakSource true n x y + weakSource false n y x = 2*waveWeight x y*hydrogenDipole n x y := by
  have ht := mul_pos (by norm_num : (0:ℝ)<2) (norm_pos_iff.mpr hx)
  have hs := mul_pos (by norm_num : (0:ℝ)<2) (norm_pos_iff.mpr hy)
  have he := residual_eq_source_sub_op (x := (2*‖x‖,2*‖y‖)) ht hs
  have src : amplitude source (2*‖x‖,2*‖y‖) = ‖x‖*‖y‖ := by
    norm_num [source,amplitude,Term.value,denominator]
    ring
  rw [src,pairRadialOp] at he
  simp only [weakSource,← radialMultiplier_eq true _ ht.ne',← radialMultiplier_eq false _ hs.ne',
    profile,orderedPair,ite_true,Bool.false_eq_true,ite_false,he,waveWeight,axisVector,direction,
    hydrogenDipole,real_inner_smul_right,inner_sub_left,real_inner_smul_left,real_inner_comm y x]
  field_simp [Real.pi_ne_zero,norm_ne_zero_iff.mpr hx,norm_ne_zero_iff.mpr hy]
  simp_rw [show ∀ s, profile true s trial = (fun t => amplitude trial (t,s)) from fun _ => rfl,
    show ∀ t, profile false t trial = (fun s => amplitude trial (t,s)) from fun _ => rfl]
  ring

private noncomputable def fluxTest (i : Bool) (n : E) (φ : E × E → ℝ) (z : E × E) : ℝ :=
  ∑ j, (waveWeight z.1 z.2 • electronFlux i n z.1 z.2) j *
    ((z.1 j/‖z.1‖)*φ z + fderiv ℝ (fun x => φ (x,z.2)) z.1 (e j))

private theorem integrated_slice (i : Bool) {n : E} (hn : ‖n‖=1) (φ : E × E → ℝ)
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hi : Integrable (fluxTest i n φ)) :
    (∫ z, fluxTest i n φ z) = ∫ z : E × E, weakSource i n z.1 z.2 * φ z := by
  change (∫ z, fluxTest i n φ z ∂volume.prod volume) = ∫ z : E × E, _ ∂volume.prod volume
  rw [integral_prod_symm _ hi,integral_prod_symm _ (weakSource_integrable i hn φ hφ.continuous hc)]
  apply integral_congr_ae
  filter_upwards with y
  have sm : ContDiff ℝ 1 (fun x => φ (x,y)) := hφ.comp (contDiff_id.prodMk contDiff_const)
  have emb : Topology.IsClosedEmbedding (fun x : E => (x,y)) := by
    refine ⟨isEmbedding_prodMkLeft y, ?_⟩
    have eq : Set.range (fun x : E => (x,y)) = Prod.snd ⁻¹' ({y} : Set E) := by
      ext ⟨a,b⟩
      simp [Prod.mk.injEq,eq_comm]
    rw [eq]
    exact isClosed_singleton.preimage continuous_snd
  have hc' : HasCompactSupport (fun x => φ (x,y)) := hc.comp_isClosedEmbedding emb
  rw [show (∫ x, fluxTest i n φ (x,y)) = _ from londonFlux_slice_weak i n y _ sm hc']
  apply integral_congr_ae
  filter_upwards [Measure.ae_ne (volume : Measure E) (0:E)] with x hx
  rw [weakSource_eq i n x y hx]

private def electronIndex (i : Bool) : Fin 2 := if i then 0 else 1

private noncomputable def lab (i : Bool) (z : E × E) : X :=
  (posCLM (electronIndex i)).adjoint z.1 + (posCLM (electronIndex (!i))).adjoint z.2

private lemma lab_positions (i : Bool) (z : E × E) :
    pos (electronIndex i) (lab i z) = z.1 ∧ pos (electronIndex (!i)) (lab i z) = z.2 := by
  cases i <;> simp [lab,electronIndex,pos_add (N := 2),adjoint_posCLM (N := 2),pos_posAdj (N := 2)]

private lemma lab_config (i : Bool) (z : E × E) :
    lab i z = hydrogenConfiguration 0 (orderedPair i z.1 z.2) := by
  apply pos_injective (N := 2)
  intro k
  have hp := hydrogenConfiguration_positions 0 (orderedPair i z.1 z.2)
  have hl := lab_positions i z
  cases i <;> fin_cases k <;> simp_all [electronIndex,orderedPair]

private lemma lab_smooth (i : Bool) : ContDiff ℝ ⊤ (lab i) :=
  (((posCLM (electronIndex i)).adjoint.contDiff.comp contDiff_fst).add
    ((posCLM (electronIndex (!i))).adjoint.contDiff.comp contDiff_snd))

private noncomputable def labHomeo (i : Bool) : (E × E) ≃ₜ X where
  toFun := lab i
  invFun x := (pos (electronIndex i) x,pos (electronIndex (!i)) x)
  left_inv z := Prod.ext (lab_positions i z).1 (lab_positions i z).2
  right_inv x := by
    apply pos_injective (N := 2)
    intro k
    have hp := lab_positions i (pos (electronIndex i) x,pos (electronIndex (!i)) x)
    cases i <;> fin_cases k <;> simp_all [electronIndex]
  continuous_toFun := (lab_smooth i).continuous
  continuous_invFun := (posCLM _).continuous.prodMk (posCLM _).continuous

private lemma lab_mp (i : Bool) : MeasurePreserving (lab i) := by
  cases i
  · have eq : lab false = hydrogenConfiguration 0 ∘ Prod.swap := funext (lab_config false)
    rw [eq]
    exact (hydrogenConfiguration_measurePreserving 0).comp Measure.measurePreserving_swap
  · have eq : lab true = hydrogenConfiguration 0 := funext (lab_config true)
    rw [eq]
    exact hydrogenConfiguration_measurePreserving 0

private noncomputable def labTest (i : Bool) (f : 𝓢(X,ℂ)) (z : E × E) : ℝ := (f (lab i z)).re

private lemma labTest_deriv (i : Bool) (f : 𝓢(X,ℂ)) (x y : E) (j : Fin 3) :
    fderiv ℝ (fun t => labTest i f (t,y)) x (e j) = (dB (idx (electronIndex i) j) f (lab i (x,y))).re := by
  have d := Complex.reCLM.hasFDerivAt.comp x (f.differentiableAt.hasFDerivAt.comp x
    ((posCLM (electronIndex i)).adjoint.hasFDerivAt.add_const ((posCLM (electronIndex (!i))).adjoint y)))
  have hb : (posCLM (electronIndex i)).adjoint (e j) = Space.basis (idx (electronIndex i) j) := by
    rw [adjoint_posCLM]
    simp [posAdj,EuclideanSpace.single,PiLp.single_apply]
  rw [dB_apply]
  change fderiv ℝ _ x _ = _
  rw [show fderiv ℝ (fun t => labTest i f (t,y)) x = _ from d.fderiv]
  simp only [ContinuousLinearMap.comp_apply,hb,Complex.reCLM_apply]
  rfl

private lemma orbital_lab (i : Bool) (z : E × E) :
    neutralProductOrbital 0 (lab i z) = waveWeight z.1 z.2 := by
  have hp := lab_positions i z
  cases i <;> simp only [electronIndex, Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true, ite_false] at hp
  all_goals
    simp only [neutralProductOrbital,waveWeight,hp.1,hp.2,sub_zero,div_mul_div_comm,
      ← sq,Real.sq_sqrt Real.pi_pos.le]
  ring

private noncomputable def labFluxTest (i : Bool) (n : E) (f : 𝓢(X,ℂ)) (x : X) : ℝ :=
  ∑ j, londonFluxComponent n (electronIndex i) j x*(pairDifferential f (electronIndex i) j x).re

private lemma fluxTest_lab (i : Bool) (n : E) (f : 𝓢(X,ℂ)) (z : E × E) :
    fluxTest i n (labTest i f) z = labFluxTest i n f (lab i z) := by
  unfold fluxTest labFluxTest
  apply Finset.sum_congr rfl
  intro j _
  rw [labTest_deriv]
  have hp := lab_positions i z
  rw [londonFluxComponent,orbital_lab,pairDifferential,hp.1,Complex.add_re,Complex.real_smul,Complex.mul_re]
  cases i <;> simp_all [labTest,electronFlux,orderedPair,electronIndex,PiLp.smul_apply,smul_eq_mul]

private lemma labFluxTest_int (i : Bool) {n : E} (hn : ‖n‖=1) (f : 𝓢(X,ℂ)) :
    Integrable (labFluxTest i n f) := by
  apply integrable_finsetSum
  intro j _
  have h := memLp_pairDifferential f (electronIndex i) j
  have hr : MemLp (fun x => (pairDifferential f (electronIndex i) j x).re) 2 volume :=
    h.of_le (Complex.continuous_re.comp_aestronglyMeasurable h.aestronglyMeasurable)
      (ae_of_all _ fun x => Complex.abs_re_le_norm _)
  exact ((londonFluxComponent_norm hn).1 _ j).integrable_mul hr

private noncomputable def labSourceTest (i : Bool) (n : E) (f : 𝓢(X,ℂ)) (x : X) : ℝ :=
  weakSource i n (pos (electronIndex i) x) (pos (electronIndex (!i)) x) * (f x).re

private lemma lab_weak (i : Bool) {n : E} (hn : ‖n‖=1) (f : 𝓢(X,ℂ)) (hc : HasCompactSupport (⇑f)) :
    Integrable (labSourceTest i n f) ∧
    (∫ x, labFluxTest i n f x) = ∫ x, labSourceTest i n f x := by
  have mp := lab_mp i
  have emb : MeasurableEmbedding (lab i) := (labHomeo i).measurableEmbedding
  have hφ : ContDiff ℝ 1 (labTest i f) :=
    Complex.reCLM.contDiff.comp ((f.smooth 1).comp ((lab_smooth i).of_le (by simp)))
  have hs : HasCompactSupport (labTest i f) :=
    (hc.comp_homeomorph (labHomeo i)).comp_left (g := Complex.re) rfl
  have left : fluxTest i n (labTest i f) = labFluxTest i n f ∘ lab i := funext (fluxTest_lab i n f)
  have right : (fun z : E × E => weakSource i n z.1 z.2 * labTest i f z) = labSourceTest i n f ∘ lab i := by
    funext z
    simp only [Function.comp_apply,labTest,labSourceTest,(lab_positions i z).1,(lab_positions i z).2]
  have hi := weakSource_integrable i hn _ hφ.continuous hs
  rw [right] at hi
  refine ⟨(mp.integrable_comp_emb emb).1 hi,?_⟩
  have id := integrated_slice i hn _ hφ hs (left ▸ (mp.integrable_comp_emb emb).2 (labFluxTest_int i hn f))
  rw [left,right] at id
  exact (mp.integral_comp emb (labFluxTest i n f)).symm.trans (id.trans (mp.integral_comp emb (labSourceTest i n f)))

/-- The Cartesian flux represents the physical dipole source on every compact
Schwartz test in the six-dimensional laboratory space. -/
theorem londonFlux_weak_identity {n : E} (hn : ‖n‖=1) (f : 𝓢(X,ℂ)) (hc : HasCompactSupport (⇑f)) :
    2*(inner ℂ (schwartzIncl volume f) (continuumSource hn)).re =
      ∑ i, ∫ x, ∑ j, londonFluxComponent n i j x*(pairDifferential f i j x).re := by
  obtain ⟨hl,el⟩ := lab_weak true hn f hc
  obtain ⟨hr,er⟩ := lab_weak false hn f hc
  rw [Fin.sum_univ_two]
  change _ = (∫ x, labFluxTest true n f x) + ∫ x, labFluxTest false n f x
  rw [el,er,← integral_add hl hr,L2.inner_def,← RCLike.re_eq_complex_re,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) (schwartzIncl volume f) (continuumSource hn)),← integral_const_mul]
  have mp := lab_mp true
  have emb : MeasurableEmbedding (lab true) := (labHomeo true).measurableEmbedding
  rw [← mp.integral_comp emb (fun x => 2 * _),← mp.integral_comp emb (fun x => labSourceTest true n f x + labSourceTest false n f x)]
  apply integral_congr_ae
  have ha : ∀ᵐ z : E × E, z.1 ≠ 0 ∧ z.2 ≠ 0 :=
    (Measure.ae_prod_iff_ae_ae ((measurableSet_singleton (0:E)).compl.prod (measurableSet_singleton (0:E)).compl)).2 (by
      filter_upwards [Measure.ae_ne (volume : Measure E) (0:E)] with x hx
      filter_upwards [Measure.ae_ne (volume : Measure E) (0:E)] with y hy
      exact ⟨hx,hy⟩)
  filter_upwards [ha,mp.quasiMeasurePreserving.ae_eq_comp (schwartzIncl_coe_ae f),
    mp.quasiMeasurePreserving.ae_eq_comp (continuumSource_ae hn)] with z hz hf hb
  have hp := lab_positions true z
  change pos 0 (lab true z) = z.1 ∧ pos 1 (lab true z) = z.2 at hp
  simp only [Function.comp_apply] at hf hb ⊢
  rw [hf,hb]
  simp only [RCLike.inner_apply,RCLike.re_eq_complex_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.conj_re,labSourceTest,electronIndex,Bool.not_false,Bool.not_true,Bool.false_eq_true,
    ite_true,ite_false,hp.1,hp.2,continuumDipoleSource,orbital_lab]
  rw [← add_mul,weakSource_sum _ _ _ hz.1 hz.2]
  ring

/-- The variational polynomial and its flux give exact rational bounds for
the continuum coefficient. -/
theorem continuumLondonCoefficient_rational_bounds {n : E} (hn : ‖n‖=1) :
    6313807/971504 ≤ continuumLondonCoefficient hn ∧
    continuumLondonCoefficient hn ≤ 16102466193941/2477527557792 := by
  obtain ⟨hm,hc⟩ := londonFluxComponent_norm hn
  have bound := continuumLondonCoefficient_le_L2_flux hn _ hm (londonFlux_weak_identity hn)
  rw [hc,angularDualCost_exact.1] at bound
  exact ⟨continuumLondonCoefficient_ge_trial hn,by norm_num at bound ⊢; exact bound⟩

/-- Rational enclosure of the continuum neutral-hydrogen reduced-resolvent
coefficient for every unit internuclear axis. -/
theorem continuumLondonCoefficient_enclosure {n : E} (hn : ‖n‖=1) :
    649/100 < continuumLondonCoefficient hn ∧ continuumLondonCoefficient hn < 650/100 :=
  ⟨lt_of_lt_of_le (by norm_num : (649/100:ℝ) < 6313807/971504) (continuumLondonCoefficient_ge_trial hn),
   continuumLondon_lt_of_londonFlux_identity hn (londonFlux_weak_identity hn)⟩

end QM.Dispersion
