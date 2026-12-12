/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.Channels.TrialMoments
import QM.Dispersion.Channels.ContinuumUpper

/-!
# Even and odd neutral-channel trials
-/

namespace QM.Dispersion
open QM.Schrodinger QM.Schrodinger.HVZ QM.Schrodinger.Kato QuantumMechanics
open MeasureTheory SpaceDHilbertSpace SchwartzMap Filter Topology
open scoped InnerProductSpace
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "S" => Space (2*3)
local notation "H" => SpaceDHilbertSpace (2*3)
local notation "P" => exchange swapElectrons

theorem swap_twice (x : H) : P (P x) = x := by
  apply Lp.ext
  have mp := (electronPerm swapElectrons).measurePreserving
  filter_upwards [exchange_swap_ae (P x),mp.quasiMeasurePreserving.ae_eq_comp (exchange_swap_ae x)] with s h₁ h₂
  have e : electronPerm swapElectrons (electronPerm swapElectrons s) = s := by
    apply pos_injective (N := 2)
    intro i
    rw [pos_electronPerm,pos_electronPerm]
    simp [swapElectrons]
  exact h₁.trans (h₂.trans (congrArg (fun y => x y) e))

/-- Sum or difference of the two assignments, according to exchange parity. -/
noncomputable def parityTrial (s : Bool) (x : H) : H := if s then x+P x else x-P x

theorem parityTrial_orthogonal (x y : H) : inner ℂ (parityTrial true x) (parityTrial false y) = 0 := by
  have h := (P).inner_map_map (parityTrial true x) (parityTrial false y)
  have he : P (parityTrial true x) = parityTrial true x := by change P (x+P x) = x+P x; rw [map_add,swap_twice x,add_comm]
  have ho : P (parityTrial false y) = -(parityTrial false y) := by change P (y-P y) = -(y-P y); rw [map_sub,swap_twice y,neg_sub]
  rw [he,ho,inner_neg_right] at h
  exact CharZero.neg_eq_self_iff.mp h

theorem parityTrial_norm_le (s : Bool) (x : H) : ‖parityTrial s x‖ ≤ 2*‖x‖ := by
  cases s
  · simpa [parityTrial,two_mul] using norm_sub_le x (P x)
  · simpa [parityTrial,two_mul] using norm_add_le x (P x)

theorem parity_inner (s : Bool) (x y : H) :
    (inner ℂ (parityTrial s x) (parityTrial s y)).re =
      2*(inner ℂ x y).re + (if s then 2 else -2)*(inner ℂ x (P y)).re := by
  have e : inner ℂ (P x) y = inner ℂ x (P y) := by
    rw [← (P).inner_map_map x (P y),swap_twice]
  cases s <;> simp only [parityTrial,Bool.false_eq_true,ite_false,ite_true,inner_add_left,inner_add_right,
    inner_sub_left,inner_sub_right,LinearIsometry.inner_map_map,e,Complex.add_re,Complex.sub_re] <;> ring

private lemma scaled_cross_re {u v : ℝ → H} {A B : ℝ}
    (hm : ∀ᶠ R in atTop, HasExchangeMoment (u R) A ∧ HasExchangeMoment (v R) B)
    {n : E} (hn : ‖n‖=1) :
    Tendsto (fun R : ℝ => R^6*(inner ℂ (translateState (posAdj 1 (R • n)) (u R))
      (P (translateState (posAdj 1 (R • n)) (v R)))).re) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ (tendsto_scaled_exchange hm hn)
  filter_upwards with R
  rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ R^6),Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)

private noncomputable abbrev lab (R : ℝ) (n : E) := translateState (posAdj (1 : Fin 2) (R • n))

theorem tendsto_parity_norm_sq (s : Bool) {n : E} (hn : ‖n‖=1) (f : 𝓢(S,ℂ)) (hc : HasCompactSupport (⇑f)) :
    Tendsto (fun R => ‖parityTrial s (lab R n (responseTrial R f))‖^2) atTop (𝓝 2) := by
  obtain ⟨A,B,m⟩ := responseTrial_moments f hc hn
  have cross := scaled_cross_re (m.mono fun _ h => ⟨h.1,h.1⟩) hn
  have c := ((tendsto_pow_atTop (by decide : 6 ≠ 0)).const_div_atTop (1:ℝ)).mul cross
  have cc : Tendsto (fun R : ℝ => (inner ℂ (lab R n (responseTrial R f)) (P (lab R n (responseTrial R f)))).re) atTop (𝓝 0) := by
    rw [zero_mul] at c
    apply c.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    field_simp
  have nn := (tendsto_responseTrial f).norm.pow 2
  rw [continuumGround_norm] at nn
  have lim := (nn.const_mul 2).add (cc.const_mul (if s then 2 else -2))
  simp only [one_pow,mul_one,mul_zero,add_zero] at lim
  apply lim.congr
  intro R
  have e := parity_inner s (lab R n (responseTrial R f)) (lab R n (responseTrial R f))
  have self (x : H) : (inner ℂ x x).re = ‖x‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  rw [self,self,LinearIsometry.norm_map] at e
  exact e.symm

theorem tendsto_parity_energy (s : Bool) {n : E} (hn : ‖n‖=1) (f : 𝓢(S,ℂ)) (hc : HasCompactSupport (⇑f)) :
    Tendsto (fun R => R^6*(inner ℂ (parityTrial s (lab R n (responseTrial R f)))
      (parityTrial s (lab R n (responseTrialAction R n f)))).re) atTop (𝓝 (2*responseTrialCoefficient hn f)) := by
  obtain ⟨A,B,m⟩ := responseTrial_moments f hc hn
  have c := scaled_cross_re m hn
  have d := tendsto_responseTrial_energy hn f hc
  change Tendsto _ _ (𝓝 (responseTrialCoefficient hn f)) at d
  have lim := (d.const_mul 2).add (c.const_mul (if s then 2 else -2))
  rw [mul_zero,add_zero] at lim
  apply lim.congr
  intro R
  rw [parity_inner,LinearIsometry.inner_map_map]
  ring

end QM.Dispersion
