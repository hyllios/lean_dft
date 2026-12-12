/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.Channels.ReducedResolvent

/-!
# Compact approximants to the continuum response

The compactly supported smooth graph core realizes arbitrarily small
dipole response residuals, while approximating the response itself in L².
-/

namespace QM.Dispersion
open QM.Schrodinger QM.Schrodinger.HVZ QuantumMechanics QuantumMechanics.SpaceDQuantumSystem
open MeasureTheory SpaceDHilbertSpace SchwartzMap Filter Topology Metric
open scoped InnerProductSpace
local notation "S" => Space (2*3)
local notation "Qpair" => independentHydrogenPair
local notation "Axis" => EuclideanSpace ℝ (Fin 3)

/-- Action of the shifted independent Hamiltonian on a Schwartz trial. -/
noncomputable def responseAction (f : 𝓢(S,ℂ)) : (Qpair).HS :=
  (Qpair).hamiltonianOperator ((Qpair).schwartzDom independentTerms independent_potential_eq f) + schwartzIncl volume f

private lemma continuous_responseAction : Continuous responseAction := by
  let A (f : 𝓢(S,ℂ)) := (Qpair).hamiltonianOperator ((Qpair).schwartzDom independentTerms independent_potential_eq f)
  suffices Continuous A from this.add (schwartzIncl volume).continuous
  apply continuous_iff_continuousAt.mpr
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hm := (schwartzIncl volume).continuous.continuousAt (x := f)
  have hk := ((schwartzIncl volume).continuous.comp (Qpair).kineticCLM.continuous).continuousAt (x := f)
  have h₁ : Tendsto (fun g => ‖schwartzIncl volume (g-f)‖) (𝓝 f) (𝓝 0) := by
    simpa only [_root_.map_sub,sub_self,norm_zero] using hm.tendsto.sub_const (schwartzIncl volume f) |>.norm
  have h₂ : Tendsto (fun g => ‖schwartzIncl volume ((Qpair).kineticCLM (g-f))‖) (𝓝 f) (𝓝 0) := by
    simpa only [Function.comp_apply,_root_.map_sub,sub_self,norm_zero] using hk.tendsto.sub_const (schwartzIncl volume ((Qpair).kineticCLM f)) |>.norm
  have lim := (h₂.const_mul (3/2:ℝ)).add (h₁.const_mul (sumKappa independentTerms (Qpair)^2/2))
  simp only [mul_zero,add_zero] at lim
  filter_upwards [lim.eventually_lt_const hε] with g hg
  rw [dist_eq_norm]
  change ‖(Qpair).hamiltonianOperator _ - (Qpair).hamiltonianOperator _‖ < _
  rw [← LinearPMap.map_sub,← schwartzDom_sub]
  exact ((Qpair).norm_hamiltonian_schwartz_le independentTerms independent_potential_eq (g-f)).trans_lt hg

/-- Smooth compact response trials converge in graph norm. -/
theorem exists_compact_response_approx {n : Axis} (hn : ‖n‖=1) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : 𝓢(S,ℂ), HasCompactSupport (⇑f) ∧
      ‖schwartzIncl volume f - (continuumResponse hn : (Qpair).HS)‖ < ε ∧
      ‖responseAction f - continuumSource hn‖ < ε := by
  let r := continuumResponse hn
  have sa := (Qpair).coulombSumHamiltonian_isEssentiallySelfAdjoint independentTerms independent_potential_eq
  obtain ⟨u,hu,hv⟩ := (LinearPMap.mem_graph_closure_iff sa.isClosable).mp (independentOperator.mem_graph r)
  have hs := hv.add hu
  rw [(continuumResponse_spec hn).2] at hs
  obtain ⟨j,h₁,h₂⟩ := ((Metric.tendsto_nhds.mp hu ε hε).and (Metric.tendsto_nhds.mp hs ε hε)).exists
  obtain ⟨f,hf⟩ : (u j : (Qpair).HS) ∈ SchwartzSubmodule (2*3) := by
    rw [← kineticOperator_domain (Q := (Qpair))]; exact (u j).property.1
  have eq : u j = (Qpair).schwartzDom independentTerms independent_potential_eq f := Subtype.ext hf.symm
  let U := (schwartzIncl volume) ⁻¹' ball (r:(Qpair).HS) ε ∩ responseAction ⁻¹' ball (continuumSource hn) ε
  have ho : IsOpen U := (isOpen_ball.preimage (schwartzIncl volume).continuous).inter
    (isOpen_ball.preimage continuous_responseAction)
  have mem : f ∈ U := by
    rw [eq] at h₁ h₂
    exact ⟨h₁,h₂⟩
  obtain ⟨g,hg,hgu⟩ := (SchwartzMap.dense_hasCompactSupport (E := S) (F := ℂ)).exists_mem_open ho ⟨f,mem⟩
  change dist (schwartzIncl volume g) (r:(Qpair).HS) < ε ∧ dist (responseAction g) (continuumSource hn) < ε at hgu
  exact ⟨g,hg,by simpa only [dist_eq_norm] using hgu.1,by simpa only [dist_eq_norm] using hgu.2⟩

end QM.Dispersion
