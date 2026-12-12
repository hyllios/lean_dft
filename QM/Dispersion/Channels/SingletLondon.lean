/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.Channels.UniformLondon

/-!
# London law in the hydrogen spin-singlet sector
-/

namespace QM.Dispersion
open QM.Schrodinger QM.Schrodinger.Kato QM.Schrodinger.HVZ QuantumMechanics
open QuantumMechanics.SpaceDQuantumSystem MeasureTheory SpaceDHilbertSpace SchwartzMap Filter Topology
open scoped InnerProductSpace
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "S" => Space (2*3)
local notation "H" => SpaceDHilbertSpace (2*3)
local notation "P" => exchange swapElectrons

private def singletValues (R : ℝ) (n : E) : Set ℝ :=
  {v | ∃ x : molecularDomain R n, ‖(x:H)‖=1 ∧ P (x:H)=(x:H) ∧
    v = (inner ℂ (x:H) ((molecule 2 ![0,R • n] (fun _ => 1)).hamiltonianOperator.closure x)).re}

/-- Electronic ground energy on symmetric spatial states of the two electrons. -/
noncomputable def hydrogenSingletEnergy (R : ℝ) (n : E) := sInf (singletValues R n)

private lemma singlet_subset (R : ℝ) (n : E) :
    singletValues R n ⊆ (molecule 2 ![0,R • n] (fun _ => 1)).formValues := by
  rintro _ ⟨x,hx,_,rfl⟩
  exact ⟨x,hx,rfl⟩

/-- A nonzero even graph trial bounds the symmetric ground energy from
above, and the unrestricted bottom bounds it from below. -/
theorem singlet_bounds_of_even_graph (R : ℝ) (n : E) (t w : H)
    (gr : ∃ v : molecularDomain R n, (v:H)=t ∧ shiftedAction R n v=w)
    (hnorm : 1 ≤ ‖parityTrial true t‖) :
    molEnergy 2 ![0,R • n] (fun _ => 1) ≤ hydrogenSingletEnergy R n ∧
    hydrogenSingletEnergy R n+1/R+1 ≤
      (inner ℂ (parityTrial true t) (parityTrial true w)).re/‖parityTrial true t‖^2 := by
  let u := parityTrial true t
  let a := parityTrial true w
  obtain ⟨x,nx,sym,val⟩ := normalized_even_graph R n t w gr hnorm
  let Q := molecule 2 ![0,R • n] (fun _ => 1)
  have mem : (inner ℂ (x:H) (Q.hamiltonianOperator.closure x)).re ∈ singletValues R n := ⟨x,nx,sym,rfl⟩
  have bd := molecule_formValues_bddBelow ![0,R • n] (fun _ => 1) 2
  have l := csInf_le (bd.mono (singlet_subset R n)) mem
  change hydrogenSingletEnergy R n ≤ _ at l
  rw [shifted_form,nx] at val
  refine ⟨csInf_le_csInf bd ⟨_,mem⟩ (singlet_subset R n),?_⟩
  change _ + (1/R+1)*1^2 = (inner ℂ u a).re/‖u‖^2 at val
  linarith

private lemma eventually_singlet_bounds {n : E} (hn : ‖n‖=1)
    (f : 𝓢(S,ℂ)) (hc : HasCompactSupport (⇑f)) :
    ∀ᶠ R : ℝ in atTop,
      let L := translateState (posAdj 1 (R • n))
      let u := parityTrial true (L (responseTrial R f))
      let a := parityTrial true (L (responseTrialAction R n f))
      molEnergy 2 ![0,R • n] (fun _ => 1) ≤ hydrogenSingletEnergy R n ∧
      hydrogenSingletEnergy R n+1/R+1 ≤ (inner ℂ u a).re/‖u‖^2 := by
  have nm := tendsto_parity_norm_sq true hn f hc
  filter_upwards [eventually_responseTrial_graph hn f hc,nm.eventually (lt_mem_nhds (show (1:ℝ)<2 by norm_num))] with R gr h
  intro L u a
  change 1 < ‖u‖^2 at h
  obtain ⟨v,hv,ha⟩ := gr
  exact singlet_bounds_of_even_graph R n _ _ ⟨v,hv,(shifted_eq R n v).trans ha⟩
    (by change 1 ≤ ‖u‖; nlinarith only [h,norm_nonneg u])

/-- The symmetric spatial ground energy has the same continuum coefficient
as the unrestricted molecular ground energy. -/
theorem hydrogen_singlet_london_asymptotic {n : E} (hn : ‖n‖=1) :
    Tendsto (fun R : ℝ => R^6*(hydrogenSingletEnergy R n+1/R+1)) atTop (𝓝 (-continuumLondonCoefficient hn)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨f,hc,_,he⟩ := exists_response_trial_coefficient hn (half_pos hε)
  have nm := tendsto_parity_norm_sq true hn f hc
  have d := (tendsto_parity_energy true hn f hc).div nm (by norm_num)
  rw [show 2*responseTrialCoefficient hn f/2=responseTrialCoefficient hn f by ring] at d
  have less : responseTrialCoefficient hn f < -continuumLondonCoefficient hn+ε := by linarith only [(abs_lt.mp he).2,hε]
  filter_upwards [eventually_hydrogen_continuum_lower hn hε,eventually_singlet_bounds hn f hc,
    d.eventually_lt_const less] with R lb h ub
  let L := translateState (posAdj 1 (R • n))
  let t := parityTrial true (L (responseTrial R f))
  let a := parityTrial true (L (responseTrialAction R n f))
  change R^6*(inner ℂ t a).re / ‖t‖^2 < _ at ub
  rw [mul_div_assoc] at ub
  have pos : 0 ≤ R^6 := by positivity
  have low := mul_le_mul_of_nonneg_left h.1 pos
  have high := mul_le_mul_of_nonneg_left h.2 pos
  change R^6*_ ≤ R^6*((inner ℂ t a).re / ‖t‖^2) at high
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [low,high,lb,ub]

end QM.Dispersion
