/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.MolecularUpperBound
import QM.Dispersion.Channels.ParityComparison

/-!
# Continuum London law for two neutral hydrogen atoms

The coefficient of the leading molecular interaction is the dipole matrix
element of the independent pair's reduced resolvent.
-/

namespace QM.Dispersion
open QM.Schrodinger QM.Schrodinger.HVZ QM.Schrodinger.Kato QuantumMechanics
open QuantumMechanics.SpaceDQuantumSystem MeasureTheory SpaceDHilbertSpace SchwartzMap Filter Topology
open scoped InnerProductSpace
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "S" => Space (2*3)
local notation "H" => SpaceDHilbertSpace (2*3)
private noncomputable abbrev labAction (R : ℝ) (n : E) (f : 𝓢(S,ℂ)) :=
  translateState (posAdj 1 (R • n)) (responseTrialAction R n f)

private lemma eventually_parity_data {n : E} (hn : ‖n‖=1) (f : 𝓢(S,ℂ)) (hc : HasCompactSupport (⇑f))
    {η : ℝ} (hη : 0 < η) (hq : |responseTrialCoefficient hn f+continuumLondonCoefficient hn|<η)
    (s : Bool) : ∀ᶠ R : ℝ in atTop,
    let v := parityTrial s (molecularTrial R n f)
    let w := parityTrial s (labAction R n f)
    1 ≤ ‖v‖ ∧ (-continuumLondonCoefficient hn-2*η)/R^6 ≤ (inner ℂ v w).re / ‖v‖^2 := by
  have nm := tendsto_parity_norm_sq s hn f hc
  have en := (tendsto_parity_energy s hn f hc).div nm (by norm_num)
  rw [show 2*responseTrialCoefficient hn f/2 = responseTrialCoefficient hn f by ring] at en
  have gt : -continuumLondonCoefficient hn-2*η < responseTrialCoefficient hn f := by linarith only [(abs_lt.mp hq).1,hη]
  filter_upwards [nm.eventually (lt_mem_nhds (show (1:ℝ) < 2 by norm_num)),en.eventually (lt_mem_nhds gt),
    eventually_gt_atTop (0:ℝ)] with R hm h hR
  intro v w
  change 1 < ‖v‖^2 at hm
  change _ < R^6*(inner ℂ v w).re / ‖v‖^2 at h
  refine ⟨by nlinarith only [hm,norm_nonneg v],(div_le_iff₀ (by positivity : 0 < R^6)).mpr ?_⟩
  exact h.le.trans_eq (by ring)

/-- Sharp lower bound for the unrestricted molecular ground energy. -/
theorem eventually_hydrogen_continuum_lower {n : E} (hn : ‖n‖=1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, -continuumLondonCoefficient hn-ε <
      R^6*(molEnergy 2 ![0,R • n] (fun _ => 1)+1/R+1) := by
  obtain ⟨γ,hγ,complement⟩ := eventually_trial_complement_gap
  let η := min (ε/8) (min 1 (ε*γ/128))
  have hη : 0 < η := lt_min (by positivity) (lt_min zero_lt_one (by positivity))
  have eη : η ≤ ε/8 := min_le_left ..
  have ηone : η ≤ 1 := (min_le_right ..).trans (min_le_left ..)
  have ηγ : η ≤ ε*γ/128 := (min_le_right ..).trans (min_le_right ..)
  have budget : 32*η^2/γ ≤ ε/4 := by
    apply (div_le_iff₀ hγ).mpr
    nlinarith only [mul_le_mul_of_nonneg_left ηone hη.le,ηγ]
  obtain ⟨f,hc,hr,hq⟩ := exists_response_trial_coefficient hn hη
  have ds := (tendsto_scaled_trialAction hn f hc).norm
  have less : ‖continuumSource hn-responseAction f‖ < 2*η := by
    rw [norm_sub_rev]; linarith only [hr,hη]
  filter_upwards [eventually_responseTrial_graph hn f hc,complement n hn f,
    eventually_parity_data hn f hc hη hq true,eventually_parity_data hn f hc hη hq false,
    ds.eventually_lt_const less,eventually_gt_atTop (0:ℝ)] with R gr gap p m ha hR
  let t := molecularTrial R n f
  let a := labAction R n f
  let e := (-continuumLondonCoefficient hn-2*η)/R^6
  have eg : ∃ v : molecularDomain R n, (v:H)=t ∧ shiftedAction R n v = a := by
    obtain ⟨v,hv,he⟩ := gr
    exact ⟨v,hv,(shifted_eq R n v).trans he⟩
  have eneg : e ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith only [continuumLondonCoefficient_pos hn,hη]) (by positivity)
  have low := molecular_parity_comparison R n t a eg eneg hγ
    (fun s => by cases s; exact m.1; exact p.1) (fun s => by cases s; exact m.2; exact p.2)
    (fun x h₁ h₂ => by rw [shifted_form]; exact gap x h₁ h₂)
  have act : R^3*‖a‖ ≤ 2*η := by
    change R^3*‖translateState _ _‖ ≤ _
    rw [LinearIsometry.norm_map]
    simpa only [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ R^3)] using ha.le
  have cost : R^6*(2*(2*‖a‖)^2/γ) ≤ 32*η^2/γ := by
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hγ.le
    nlinarith only [pow_le_pow_left₀ (by positivity : 0 ≤ R^3*‖a‖) act 2]
  have scaled := mul_le_mul_of_nonneg_left low (show 0 ≤ R^6 by positivity)
  rw [mul_sub,show R^6*e = -continuumLondonCoefficient hn-2*η by dsimp [e]; field_simp] at scaled
  linarith only [scaled,cost,budget,eη,hε]

/-- The continuum neutral-hydrogen London coefficient is the exact leading
coefficient of the unrestricted Born–Oppenheimer molecular energy. -/
theorem hydrogen_london_asymptotic {n : E} (hn : ‖n‖=1) :
    Tendsto (fun R : ℝ => R^6*(molEnergy 2 ![0,R • n] (fun _ => 1)+1/R+1))
      atTop (𝓝 (-continuumLondonCoefficient hn)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_hydrogen_continuum_lower hn hε,eventually_hydrogen_continuum_upper hn hε] with R hl hu
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

/-- The rational trial certificate gives a rigorous numerical lower bound for
the physical continuum coefficient. -/
theorem continuumLondonCoefficient_ge_trial {n : E} (hn : ‖n‖=1) :
    (6313807/971504 : ℝ) ≤ continuumLondonCoefficient hn := by
  by_contra! h
  let ε := ((6313807/971504 : ℝ)-continuumLondonCoefficient hn)/2
  have he : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨R,hl,hu⟩ := ((eventually_hydrogen_continuum_lower hn he).and
    (eventually_hydrogen_scaled_energy_lt hn he)).exists
  dsimp [ε] at hl hu
  linarith

end QM.Dispersion
