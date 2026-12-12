/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.Channels.WindowOverlap

/-!
# Uniform molecular gap perpendicular to the graph trials
-/

namespace QM.Dispersion
open QM.Schrodinger QM.Schrodinger.Kato QM.Schrodinger.HVZ QuantumMechanics
open QuantumMechanics.SpaceDQuantumSystem MeasureTheory SpaceDHilbertSpace SchwartzMap Filter Topology
open scoped InnerProductSpace
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "S" => Space (2*3)
local notation "H" => SpaceDHilbertSpace (2*3)
local notation "σ" => Equiv.swap (0 : Fin 2) 1

private noncomputable def penalty (z : E) (x : H) : ℝ :=
  ‖inner ℂ (molecularWindow z) x‖^2 + ‖inner ℂ (exchange σ (molecularWindow z)) x‖^2

private lemma penalty_continuous (z : E) : Continuous (penalty z) := by
  unfold penalty
  fun_prop

theorem molecular_graph_penalty :
    ∃ δ C D : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 ≤ D ∧ ∀ z : E, 0 < ‖z‖ →
      let Q := molecule 2 ![0,z] (fun _ => 1)
      ∀ x : Q.hamiltonianOperator.closure.domain,
        (-1+δ-8/‖z‖-C/‖z‖^2)*‖(x:H)‖^2 ≤
          (inner ℂ (x:H) (Q.hamiltonianOperator.closure x)).re + D*penalty z (x:H) := by
  obtain ⟨δ,C,D,hd,hC,hD,gap⟩ := hydrogen_molecular_overlap_lower
  refine ⟨δ,C,D,hd,hC,hD,?_⟩
  intro z hz Q x
  have cl := (essSA_molecule ![0,z] (fun _ => 1) 2).isClosable
  obtain ⟨u,hu,hv⟩ := (LinearPMap.mem_graph_closure_iff cl).mp (Q.hamiltonianOperator.closure.mem_graph x)
  apply le_of_tendsto_of_tendsto' ((hu.norm.pow 2).const_mul _) (((Complex.continuous_re.tendsto _).comp
    (hu.inner hv)).add ((((penalty_continuous z).tendsto _).comp hu).const_mul D))
  intro k
  obtain ⟨f,hf⟩ := exists_schwartz_of_mem_domain ![0,z] (fun _ => 1) (u k)
  have hQ := molecule_potential ![0,z] (fun _ => 1) 2
  have he : Q.schwartzDom _ hQ f = u k := Subtype.ext hf.symm
  have g := gap z hz f
  rw [← norm_schwartzIncl_sq,neutral_penalty_eq z (norm_pos_iff.mp hz),← Q.form_schwartz _ rfl hQ,he,← hf] at g
  exact g

/-- Molecular graph trial in laboratory coordinates. -/
noncomputable def molecularTrial (R : ℝ) (n : E) (f : 𝓢(S,ℂ)) : H :=
  translateState (posAdj 1 (R • n)) (responseTrial R f)

private lemma penalty_le (z : E) (v x : H) (h₁ : inner ℂ v x = 0)
    (h₂ : inner ℂ (exchange σ v) x = 0) :
    penalty z x ≤ 2*‖molecularWindow z-v‖^2*‖x‖^2 := by
  have e (k t : H) (h : inner ℂ t x = 0) : ‖inner ℂ k x‖^2 ≤ ‖k-t‖^2*‖x‖^2 := by
    have cs := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) (k-t) x) 2
    simpa only [inner_sub_left,h,sub_zero,mul_pow] using cs
  have p := e (molecularWindow z) _ h₁
  have q := e (exchange σ (molecularWindow z)) _ h₂
  rw [← map_sub,LinearIsometry.norm_map] at q
  unfold penalty
  linarith only [p,q]

/-- The gap on the complement of both neutral assignments is uniform
over the L² ball of response corrections at each separation. -/
theorem eventually_bounded_trial_complement_gap :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (n : E), ‖n‖=1 → ∀ M : ℝ, ∀ᶠ R : ℝ in atTop,
      ∀ f : 𝓢(S,ℂ), ‖schwartzIncl volume f‖ ≤ M →
      let Q := molecule 2 ![0,R • n] (fun _ => 1)
      ∀ x : Q.hamiltonianOperator.closure.domain,
        inner ℂ (molecularTrial R n f) (x:H) = 0 →
        inner ℂ (exchange σ (molecularTrial R n f)) (x:H) = 0 →
        γ*‖(x:H)‖^2 ≤ (inner ℂ (x:H) (Q.hamiltonianOperator.closure x)).re +
          (1/R+1)*‖(x:H)‖^2 := by
  obtain ⟨δ,C,D,hd,hC,hD,gap⟩ := molecular_graph_penalty
  refine ⟨δ/2,by positivity,fun n hn M => ?_⟩
  let d (R : ℝ) := ‖localizedGround (R • n)-continuumGround‖ + M/R^3
  have lim : Tendsto d atTop (𝓝 0) := by
    have hg := ((tendsto_localizedGround hn).sub_const continuumGround).norm
    simpa only [sub_self,norm_zero,zero_add] using hg.add ((tendsto_pow_atTop (by decide : 3 ≠ 0)).const_div_atTop M)
  have err := ((tendsto_id.const_div_atTop (8:ℝ)).add ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_div_atTop C)).add
    ((lim.pow 2).const_mul (2*D))
  simp only [zero_add,zero_pow (by decide : 2 ≠ 0),mul_zero] at err
  filter_upwards [err.eventually_lt_const (show 0 < δ/2 by positivity),eventually_gt_atTop (0:ℝ)] with R herr hR
  intro f hf Q x h₁ h₂
  have hz : ‖R • n‖ = R := by simp [norm_smul,hn,abs_of_pos hR]
  have g := gap _ (hz.trans_gt hR) x
  rw [hz] at g
  have p := penalty_le (R • n) _ _ h₁ h₂
  have dist : ‖molecularWindow (R • n)-molecularTrial R n f‖ ≤ d R := by
    unfold molecularWindow molecularTrial d responseTrial
    rw [← map_sub,LinearIsometry.norm_map,sub_sub_eq_add_sub,add_sub_right_comm]
    have tri := norm_add_le (localizedGround (R • n)-continuumGround)
      (((1/R^3:ℝ):ℂ) • schwartzIncl volume f)
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)] at tri
    exact tri.trans (add_le_add le_rfl (by simpa only [one_div,div_eq_inv_mul,mul_one] using mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ (R^3)⁻¹)))
  have cost := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) dist 2) (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg ‖(x:H)‖)
  replace p := p.trans cost
  have small : (8/R+C/R^2+2*D*d R^2)*‖(x:H)‖^2 ≤ δ/2*‖(x:H)‖^2 :=
    mul_le_mul_of_nonneg_right (le_of_lt herr) (sq_nonneg _)
  have extra : 0 ≤ 1/R*‖(x:H)‖^2 := by positivity
  linarith only [g,mul_le_mul_of_nonneg_left p hD,small,extra]

/-- A common spectral gap for every compact response trial and fixed axis.
The separation at which it applies can depend on the trial. -/
theorem eventually_trial_complement_gap :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (n : E), ‖n‖=1 → ∀ f : 𝓢(S,ℂ), ∀ᶠ R : ℝ in atTop,
      let Q := molecule 2 ![0,R • n] (fun _ => 1)
      ∀ x : Q.hamiltonianOperator.closure.domain,
        inner ℂ (molecularTrial R n f) (x:H) = 0 →
        inner ℂ (exchange σ (molecularTrial R n f)) (x:H) = 0 →
        γ*‖(x:H)‖^2 ≤ (inner ℂ (x:H) (Q.hamiltonianOperator.closure x)).re +
          (1/R+1)*‖(x:H)‖^2 := by
  obtain ⟨γ,hγ,uniform⟩ := eventually_bounded_trial_complement_gap
  exact ⟨γ,hγ,fun n hn f => (uniform n hn ‖schwartzIncl volume f‖).mono fun _ h => h f le_rfl⟩

end QM.Dispersion
