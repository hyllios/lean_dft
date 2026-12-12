/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.Channels.MolecularGraph
import QM.Dispersion.Channels.InteractionLimits

/-!
# A molecular trial from a compact response approximant

Subtracting a compact independent-atom response at order R⁻³ gives a
molecular domain vector. Its scaled graph residual converges to the
independent response error and its scaled energy has the continuum
variational value.
-/

namespace QM.Dispersion
open QM.Schrodinger QM.Schrodinger.HVZ QM.Schrodinger.Kato QuantumMechanics
open QuantumMechanics.SpaceDQuantumSystem MeasureTheory SpaceDHilbertSpace SchwartzMap Filter Topology
open scoped InnerProductSpace ComplexConjugate
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "S" => Space (2*3)
local notation "H" => SpaceDHilbertSpace (2*3)

/-- The single-assignment trial in relative coordinates before translating the second electron. -/
noncomputable def responseTrial (R : ℝ) (f : 𝓢(S,ℂ)) : H :=
  continuumGround - ((1/R^3:ℝ):ℂ) • schwartzIncl volume f

/-- Its molecular action including the nuclear energy and dissociation shift, in relative coordinates. -/
noncomputable def responseTrialAction (R : ℝ) (n : E) (f : 𝓢(S,ℂ)) : H :=
  interactionImage R n continuumGround - ((1/R^3:ℝ):ℂ) •
    (responseAction f + interactionImage R n (schwartzIncl volume f))

/-- Embed a Schwartz response trial in the closed independent operator domain. -/
noncomputable def responseCoreVector (f : 𝓢(S,ℂ)) : independentOperator.domain :=
  ⟨schwartzIncl volume f,independentHydrogenPair.hamiltonianOperator.le_closure.1
    (independentHydrogenPair.mem_hamiltonian_domain_schwartz independentTerms independent_potential_eq f)⟩

theorem responseCoreVector_action (f : 𝓢(S,ℂ)) :
    independentOperator (responseCoreVector f) + (responseCoreVector f : H) = responseAction f := by
  have eq : independentOperator (responseCoreVector f) = independentHydrogenPair.hamiltonianOperator
      (independentHydrogenPair.schwartzDom independentTerms independent_potential_eq f) :=
    (independentHydrogenPair.hamiltonianOperator.le_closure.2 rfl).symm
  rw [eq]; rfl

/-- The trial and its shifted action belong to the molecular graph at any
finite separation where the interaction image represents multiplication. -/
theorem responseTrial_graph_of_image {R : ℝ} (hr : 1 ≤ R) (n : E) (f : 𝓢(S,ℂ))
    (hit : ⇑(interactionImage R n (schwartzIncl volume f)) =ᵐ[volume]
      fun x => (interactionMultiplier R n x:ℂ)*schwartzIncl volume f x) :
    let a := posAdj (1 : Fin 2) (R • n)
    let Q := molecule 2 ![0,R • n] (fun _ => 1)
    ∃ t : Q.hamiltonianOperator.closure.domain, (t:H) = translateState a (responseTrial R f) ∧
      Q.hamiltonianOperator.closure t + ((1/R:ℝ):ℂ) • (t:H) + (t:H) =
        translateState a (responseTrialAction R n f) := by
  obtain ⟨w,hw,he⟩ := continuumGround_graph
  intro a Q
  let c : ℂ := ((1/R^3:ℝ):ℂ)
  let u := w - c • responseCoreVector f
  let h := interactionImage R n continuumGround - c • interactionImage R n (schwartzIncl volume f)
  have ue : (u:H) = responseTrial R f := by change (w:H)-c • schwartzIncl volume f = _; rw [hw]; rfl
  have hg := groundInteraction_ae hr n
  rw [← interactionImage_ground hr n] at hg
  have coeff : ⇑h =ᵐ[volume] fun x => (interactionMultiplier R n x:ℂ)*(u:H) x := by
    rw [ue]
    filter_upwards [hg,hit,Lp.coeFn_sub (interactionImage R n continuumGround) (c • interactionImage R n (schwartzIncl volume f)),
      Lp.coeFn_smul c (interactionImage R n (schwartzIncl volume f)),Lp.coeFn_sub continuumGround (c • schwartzIncl volume f),
      Lp.coeFn_smul c (schwartzIncl volume f)] with x hw' hf hh hs ht hu
    change (interactionImage R n continuumGround - c • interactionImage R n (schwartzIncl volume f)) x =
      _ * (continuumGround - c • schwartzIncl volume f) x
    rw [hh,Pi.sub_apply,hs,Pi.smul_apply,ht,Pi.sub_apply,hu,Pi.smul_apply,hw',hf]
    simp only [smul_eq_mul]; ring
  obtain ⟨t,ht,ha⟩ := molecular_graph_of_interaction R n u h coeff
  refine ⟨t,ht.trans (congrArg _ ue),?_⟩
  rw [ha,ht,← map_add]
  apply congrArg (translateState a)
  have eq : independentOperator u = independentOperator w - c • independentOperator (responseCoreVector f) := by
    change independentOperator.toFun (w-c • responseCoreVector f) = _
    rw [map_sub,map_smul]; rfl
  rw [eq,he,ue]
  have act := responseCoreVector_action f
  change independentOperator (responseCoreVector f) + schwartzIncl volume f = responseAction f at act
  simp only [responseTrialAction,responseTrial,← act,smul_add,h,c]
  abel

/-- The trial and its indicated shifted action belong to the molecular graph. -/
theorem eventually_responseTrial_graph {n : E} (hn : ‖n‖=1) (f : 𝓢(S,ℂ)) (hc : HasCompactSupport (⇑f)) :
    ∀ᶠ R : ℝ in atTop, let a := posAdj (1 : Fin 2) (R • n)
      let Q := molecule 2 ![0,R • n] (fun _ => 1)
      ∃ t : Q.hamiltonianOperator.closure.domain, (t:H) = translateState a (responseTrial R f) ∧
        Q.hamiltonianOperator.closure t + ((1/R:ℝ):ℂ) • (t:H) + (t:H) =
        translateState a (responseTrialAction R n f) := by
  filter_upwards [eventually_interactionImage_trial f hc hn,eventually_ge_atTop (1:ℝ)] with R hit hr
  exact responseTrial_graph_of_image hr n f hit

theorem tendsto_responseTrial (f : 𝓢(S,ℂ)) : Tendsto (fun R : ℝ => responseTrial R f) atTop (𝓝 continuumGround) := by
  have h := (tendsto_pow_atTop (by decide : 3 ≠ 0)).const_div_atTop (1:ℝ)
  have c := (Complex.continuous_ofReal.tendsto 0).comp h
  simpa only [responseTrial,Complex.ofReal_zero,zero_smul,sub_zero,Function.comp_def] using
    (tendsto_const_nhds (x := continuumGround)).sub (c.smul_const (schwartzIncl volume f))

theorem tendsto_scaled_trialAction {n : E} (hn : ‖n‖=1) (f : 𝓢(S,ℂ)) (hc : HasCompactSupport (⇑f)) :
    Tendsto (fun R : ℝ => ((R^3:ℝ):ℂ) • responseTrialAction R n f) atTop (𝓝 (continuumSource hn-responseAction f)) := by
  have h := (tendsto_scaled_groundInteraction hn).sub ((tendsto_const_nhds (x := responseAction f)).add
    (tendsto_interactionImage_trial f hc hn))
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  simp only [responseTrialAction,smul_sub,smul_smul]
  rw [← Complex.ofReal_mul,show R^3*(1/R^3)=1 by field_simp,Complex.ofReal_one,one_smul]

private lemma cross_eq (R : ℝ) (n : E) (f : 𝓢(S,ℂ)) (hr : 1 ≤ R)
    (h : ⇑(interactionImage R n (schwartzIncl volume f)) =ᵐ[volume] fun x =>
      (interactionMultiplier R n x : ℂ)*schwartzIncl volume f x) :
    inner ℂ continuumGround (interactionImage R n (schwartzIncl volume f)) =
      inner ℂ (interactionImage R n continuumGround) (schwartzIncl volume f) := by
  rw [interactionImage_ground hr,inner_eq_integral_conj_mul,inner_eq_integral_conj_mul]
  apply integral_congr_ae
  filter_upwards [h,groundInteraction_ae hr n] with x hx hv
  rw [hx,hv,map_mul,Complex.conj_ofReal]; ring

private lemma ground_action_orth (f : 𝓢(S,ℂ)) : inner ℂ continuumGround (responseAction f) = 0 := by
  obtain ⟨w,hw,he⟩ := continuumGround_graph
  rw [← responseCoreVector_action,inner_add_right,← hw,← LinearPMap.IsSelfAdjoint.isSymmetric independentOperator_selfAdjoint,
    he,inner_neg_left,hw,neg_add_cancel]

/-- Exact scaled energy before passage to the large-separation limit.
The trial may depend on separation in applications of this identity. -/
theorem responseTrial_energy_identity (R : ℝ) (n : E) (f : 𝓢(S,ℂ)) (hr : 1 ≤ R)
    (hit : ⇑(interactionImage R n (schwartzIncl volume f)) =ᵐ[volume] fun x =>
      (interactionMultiplier R n x : ℂ)*schwartzIncl volume f x) :
    let F := schwartzIncl volume f
    let V := interactionImage R n F
    let G := interactionImage R n continuumGround
    R^6*(inner ℂ (responseTrial R f) (responseTrialAction R n f)).re =
      R^6*(inner ℂ continuumGround G).re - 2*(inner ℂ F (((R^3:ℝ):ℂ) • G)).re +
      (inner ℂ F (responseAction f)).re + (inner ℂ F V).re := by
  intro F V G
  symm
  have hR := zero_lt_one.trans_le hr
  have cross := cross_eq R n f hr hit
  have re : (inner ℂ G F).re = (inner ℂ F G).re := by rw [← inner_conj_symm F G,Complex.conj_re]
  change ((R^6*(inner ℂ continuumGround G).re - 2*(inner ℂ F (((R^3:ℝ):ℂ) • G)).re) +
    (inner ℂ F (responseAction f)).re) + (inner ℂ F V).re = _
  change _ = R^6*(inner ℂ (continuumGround-((1/R^3:ℝ):ℂ) • F) (G-((1/R^3:ℝ):ℂ) • (responseAction f + V))).re
  change inner ℂ continuumGround V = inner ℂ G F at cross
  simp only [inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,inner_add_right,Complex.conj_ofReal,
    ground_action_orth,cross,Complex.sub_re,Complex.add_re,Complex.zero_re,Complex.re_ofReal_mul,re]
  field_simp
  ring

/-- Scaled expectation for an arbitrary compact response trial. -/
theorem tendsto_responseTrial_energy {n : E} (hn : ‖n‖=1) (f : 𝓢(S,ℂ)) (hc : HasCompactSupport (⇑f)) :
    Tendsto (fun R : ℝ => R^6*(inner ℂ (responseTrial R f) (responseTrialAction R n f)).re) atTop
      (𝓝 ((inner ℂ (schwartzIncl volume f) (responseAction f)).re -
          2*(inner ℂ (schwartzIncl volume f) (continuumSource hn)).re)) := by
  let F := schwartzIncl volume f
  let V (R : ℝ) := interactionImage R n F
  let G (R : ℝ) := interactionImage R n continuumGround
  have l := (Complex.continuous_re.tendsto _).comp ((tendsto_const_nhds (x := F)).inner (tendsto_scaled_groundInteraction hn))
  have v := (Complex.continuous_re.tendsto _).comp ((tendsto_const_nhds (x := F)).inner (tendsto_interactionImage_trial f hc hn))
  have h := (((tendsto_scaled_direct hn).sub (l.const_mul 2)).add (tendsto_const_nhds (x := (inner ℂ F (responseAction f)).re))).add v
  simp only [inner_zero_right,Complex.zero_re,add_zero,zero_sub] at h
  rw [show -(2*(inner ℂ F (continuumSource hn)).re)+(inner ℂ F (responseAction f)).re =
    (inner ℂ F (responseAction f)).re-2*(inner ℂ F (continuumSource hn)).re by ring] at h
  apply h.congr'
  filter_upwards [eventually_interactionImage_trial f hc hn,eventually_ge_atTop (1:ℝ)] with R hit hr
  exact (responseTrial_energy_identity R n f hr hit).symm

end QM.Dispersion
