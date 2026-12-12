/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.Channels.ResponseTrial

/-!
# Sharp continuum London upper bound

Compact approximants to the actual six-dimensional reduced resolvent supply
molecular Rayleigh quotients with leading coefficient arbitrarily close to
the continuum London coefficient.
-/

namespace QM.Dispersion
open QM.Schrodinger QM.Schrodinger.Kato QM.Schrodinger.HVZ QuantumMechanics QuantumMechanics.SpaceDQuantumSystem
open MeasureTheory SpaceDHilbertSpace SchwartzMap Filter Topology Metric
open scoped InnerProductSpace
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "S" => Space (2*3)
local notation "H" => SpaceDHilbertSpace (2*3)

/-- Relative energy coefficient of a compact response test. -/
noncomputable def responseTrialCoefficient {n : E} (hn : ‖n‖=1) (f : 𝓢(S,ℂ)) : ℝ :=
  (inner ℂ (schwartzIncl volume f) (responseAction f)).re - 2*(inner ℂ (schwartzIncl volume f) (continuumSource hn)).re

/-- Both the residual and the coefficient error can be made arbitrarily small
with the same compactly supported smooth trial. -/
theorem exists_response_trial_coefficient {n : E} (hn : ‖n‖=1) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : 𝓢(S,ℂ), HasCompactSupport (⇑f) ∧ ‖responseAction f-continuumSource hn‖ < ε ∧
      |responseTrialCoefficient hn f + continuumLondonCoefficient hn| < ε := by
  let b := continuumSource hn
  let r : H := continuumResponse hn
  let F (p : H × H) := (inner ℂ p.1 p.2).re - 2*(inner ℂ p.1 b).re
  have hc : Continuous F := by dsimp [F]; fun_prop
  have eq : F (r,b) = -continuumLondonCoefficient hn := by
    have e : (inner ℂ r b).re = (inner ℂ b r).re := by rw [← inner_conj_symm b r,Complex.conj_re]
    dsimp only [F]
    rw [e]
    change _ = -(inner ℂ b r).re
    ring
  obtain ⟨d,hd,h⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := (r,b))) ε hε
  obtain ⟨f,hf,hr,hb⟩ := exists_compact_response_approx hn (lt_min hd hε)
  have near : dist ((schwartzIncl volume f : H),responseAction f) (r,b) < d := by
    rw [Prod.dist_eq,max_lt_iff,dist_eq_norm,dist_eq_norm]
    exact ⟨hr.trans_le (min_le_left ..),hb.trans_le (min_le_left ..)⟩
  have q := h near
  rw [eq,Real.dist_eq,sub_neg_eq_add] at q
  exact ⟨f,hf,hb.trans_le (min_le_right ..),q⟩

private lemma shifted_re {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (x y : V) (c : ℝ) :
    (inner ℂ x (y+(c:ℂ) • x+x)).re = (inner ℂ x y).re + c*‖x‖^2 + ‖x‖^2 := by
  rw [inner_add_right,inner_add_right,inner_smul_right,inner_self_eq_norm_sq_to_K,
    Complex.add_re,Complex.add_re,Complex.re_ofReal_mul]
  change _ + c*((‖x‖ : ℂ)^2).re + ((‖x‖ : ℂ)^2).re = _
  rw [← Complex.ofReal_pow,Complex.ofReal_re]

private lemma eventually_trial_variational {n : E} (hn : ‖n‖=1) (f : 𝓢(S,ℂ)) (hc : HasCompactSupport (⇑f)) :
    ∀ᶠ R : ℝ in atTop, (molEnergy 2 ![0,R • n] (fun _ => 1) + 1/R+1)*‖responseTrial R f‖^2 ≤
      (inner ℂ (responseTrial R f) (responseTrialAction R n f)).re := by
  filter_upwards [eventually_responseTrial_graph hn f hc] with R hg
  obtain ⟨t,ht,he⟩ := hg
  let a := posAdj (1 : Fin 2) (R • n)
  have h := formEnergy_mul_le (molecule_formValues_bddBelow ![0,R • n] (fun _ => 1) 2) t
  have v := congrArg (fun u : H => (inner ℂ (t:H) u).re) he
  change (inner ℂ (t:H) (_ + ((1/R:ℝ):ℂ) • (t:H) + (t:H))).re = (inner ℂ (t:H) (translateState a (responseTrialAction R n f))).re at v
  rw [shifted_re] at v
  have ne : ‖(t:H)‖ = ‖responseTrial R f‖ := ht ▸ (translateState a).norm_map _
  rw [ht,LinearIsometry.inner_map_map] at v
  rw [← ne]
  change molEnergy 2 ![0,R • n] (fun _ => 1)*‖(t:H)‖^2 ≤ _ at h
  rw [ht] at h ⊢
  linarith only [v,h]

/-- The molecular energy including nuclear repulsion has a scaled upper
bound with the actual reduced-resolvent coefficient. -/
theorem eventually_hydrogen_continuum_upper {n : E} (hn : ‖n‖=1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, R^6*(molEnergy 2 ![0,R • n] (fun _ => 1)+1/R+1) <
      -continuumLondonCoefficient hn + ε := by
  obtain ⟨f,hf,_,hq⟩ := exists_response_trial_coefficient hn (half_pos hε)
  have nm := (tendsto_responseTrial f).norm.pow 2
  rw [continuumGround_norm,one_pow] at nm
  have val := (tendsto_responseTrial_energy hn f hf).div nm one_ne_zero
  rw [div_one] at val
  have strict : responseTrialCoefficient hn f < -continuumLondonCoefficient hn + ε := by
    have s := (abs_lt.mp hq).2
    linarith
  filter_upwards [val.eventually_lt_const strict,nm.eventually_const_lt zero_lt_one,
    eventually_trial_variational hn f hf] with R v m hb
  apply lt_of_le_of_lt _ v
  apply (le_div_iff₀ m).mpr
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

end QM.Dispersion
