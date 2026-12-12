/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.Channels.Response.Parity
import QM.Dispersion.Channels.SingletLondon

/-!
# Seventh-order remainder for the hydrogen singlet ground energy

The even trial bounds the symmetric ground energy from above. A spectral
gap on the complement of both neutral assignments controls the unrestricted
bottom from below by the squared residual of their molecular trial.
-/

namespace QM.Dispersion
open QM.Schrodinger QM.Schrodinger.HVZ QM.Schrodinger.Kato QuantumMechanics
open MeasureTheory SpaceDHilbertSpace SchwartzMap Filter Topology
open scoped InnerProductSpace
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "H" => SpaceDHilbertSpace (2*3)

/-- For each unit internuclear axis, the singlet ground energy including
nuclear repulsion has a two-sided seventh-order remainder about the
continuum London coefficient. -/
theorem hydrogen_singlet_london_seventh_order {n : E} (hn : ‖n‖=1) :
    ∃ A R₀ : ℝ, 0 < A ∧ 0 < R₀ ∧ ∀ {R : ℝ}, R₀ ≤ R →
      |hydrogenSingletEnergy R n + 1/R + 1 + continuumLondonCoefficient hn/R^6| ≤ A/R^7 := by
  obtain ⟨M,K,_,hK,trials⟩ := eventually_seventh_order_parity_trial hn
  obtain ⟨γ,hγ,complement⟩ := eventually_bounded_trial_complement_gap
  let c := continuumLondonCoefficient hn
  let A := K+8*K/γ+1
  have hA : 0 < A := by dsimp [A]; positivity
  have eventual : ∀ᶠ R : ℝ in atTop,
      |hydrogenSingletEnergy R n+1/R+1+c/R^6| ≤ A/R^7 := by
    filter_upwards [trials,complement n hn M,eventually_ge_atTop (1:ℝ)] with R tr gap hr
    have hp := zero_lt_one.trans_le hr
    obtain ⟨f,hm,graph,action,parity⟩ := tr
    let t := molecularTrial R n f
    let w := translateState (posAdj (1 : Fin 2) (R • n)) (responseTrialAction R n f)
    let q (s : Bool) := (inner ℂ (parityTrial s t) (parityTrial s w)).re/‖parityTrial s t‖^2
    have hq (s : Bool) : |R^6*q s+c| ≤ K/R := by
      apply (le_div_iff₀ hp).2
      have h := (parity s).2
      change R*|R^6*(inner ℂ (parityTrial s t) (parityTrial s w)).re/‖parityTrial s t‖^2+c| ≤ K at h
      rw [mul_comm]
      simpa only [q,mul_div_assoc] using h
    let e := (-c-K/R)/R^6
    have he : e ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos_of_le (le_trans (neg_nonpos.mpr (continuumLondonCoefficient_pos hn).le) (div_nonneg hK hp.le))) (pow_nonneg hp.le _)
    have low (s : Bool) : e ≤ q s := by
      apply (div_le_iff₀ (pow_pos hp _)).2
      linarith only [(abs_le.mp (hq s)).1]
    have gap' := gap f hm
    have lower := molecular_parity_comparison R n t w graph he hγ (fun s => (parity s).1) low
      (fun x h₁ h₂ => by rw [shifted_form]; exact gap' x h₁ h₂)
    have ⟨lowerS,upperS⟩ := singlet_bounds_of_even_graph R n t w graph (parity true).1
    let U := hydrogenSingletEnergy R n+1/R+1
    change U ≤ q true at upperS
    have l : e - 2*(2*‖w‖)^2/γ ≤ U :=
      lower.trans (add_le_add (add_le_add lowerS le_rfl) le_rfl)
    have power : R^7 = R*R^6 := by ring
    have e7 : R^7*e = -R*c-K := by dsimp only [e]; field_simp
    have cost : R^7*(2*(2*‖w‖)^2/γ) ≤ 8*K/γ := by
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hγ.le
      change R^7*‖w‖^2 ≤ K at action
      linarith only [action]
    have lo := mul_le_mul_of_nonneg_left l (pow_nonneg hp.le 7)
    rw [mul_sub,e7] at lo
    have up := mul_le_mul_of_nonneg_left upperS (pow_nonneg hp.le 6)
    have b := (abs_le.mp (hq true)).2
    have lim := (le_div_iff₀ hp).1 b
    change |U+c/R^6| ≤ A/R^7
    apply (le_div_iff₀ (pow_pos hp _)).2
    rw [← abs_of_pos (pow_pos hp 7),← abs_mul,abs_le]
    have scale : (U+c/R^6)*R^7 = R^7*U+R*c := by field_simp
    rw [scale]
    dsimp only [A]
    constructor
    · linarith only [lo,cost]
    · have hq' := mul_le_mul_of_nonneg_right up hp.le
      rw [power]
      nlinarith only [hq',lim,div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hK) hγ.le]
  obtain ⟨r,hr⟩ := eventually_atTop.1 eventual
  exact ⟨A,max 1 r,hA,zero_lt_one.trans_le (le_max_left ..),fun h => hr _ ((le_max_right ..).trans h)⟩

end QM.Dispersion
