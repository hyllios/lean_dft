/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.Channels.ReducedResolvent

/-!
# Error bound from the continuum response residual

The atomic spectral gap controls the loss in the London variational
functional quadratically in the residual, for every operator-domain trial.
-/

namespace QM.Dispersion
open QM.Schrodinger QM.Schrodinger.HVZ QuantumMechanics SpaceDHilbertSpace
open scoped InnerProductSpace
local notation "H" => SpaceDHilbertSpace (2*3)
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "T" => independentOperator

/-- The gap constant works for every axis and every trial, including trials
with a ground-state component. -/
theorem continuumLondon_residual_bound :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : E} (hn : ‖n‖=1) (x : (T).domain),
      let loss := continuumLondonCoefficient hn -
        (2*(inner ℂ (continuumSource hn) (x:H)).re - independentExcitation x)
      0 ≤ loss ∧ δ*loss ≤ ‖(T) x + (x:H) - continuumSource hn‖^2 := by
  obtain ⟨δ,hδ,gap⟩ := independentOperator_gap
  refine ⟨δ,hδ,?_⟩
  intro n hn x
  dsimp only
  rw [continuumLondon_variational]
  let e := x-continuumResponse hn
  let b := (T) x + (x:H) - continuumSource hn
  have residual : (T) e + (e:H) = b := by
    change (T) (x-continuumResponse hn) + ((x-continuumResponse hn : (T).domain):H) = _
    rw [show (T) (x-continuumResponse hn) = (T) x - (T) (continuumResponse hn) from (T).toFun.map_sub _ _,Submodule.coe_sub]
    dsimp only [b]
    rw [← (continuumResponse_spec hn).2]
    abel
  have sym (s t : (T).domain) : inner ℂ ((T) s + (s:H)) (t:H) = inner ℂ (s:H) ((T) t + (t:H)) := by
    rw [inner_add_left,inner_add_right,LinearPMap.IsSelfAdjoint.isSymmetric independentOperator_selfAdjoint s t]
  obtain ⟨w,hw,neg⟩ := continuumGround_graph
  have orth : inner ℂ continuumGround b = 0 := by
    rw [← hw,← residual,← sym,neg,hw,neg_add_cancel,inner_zero_left]
  obtain ⟨t,⟨perp,solve⟩,_⟩ := exists_unique_independent_response orth
  have energy : independentExcitation e = (inner ℂ (t:H) b).re := by
    unfold independentExcitation
    rw [residual,← solve,← sym,residual]
    rw [solve,← inner_conj_symm (t:H) b,Complex.conj_re]
  have cs : independentExcitation e ≤ ‖(t:H)‖*‖b‖ := by
    rw [energy]
    exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm ..))
  have g := gap t
  rw [perp,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at g
  have low : δ*‖(t:H)‖^2 ≤ independentExcitation e := by
    rw [energy,← solve,inner_add_right,Complex.add_re,show (inner ℂ (t:H) (t:H)).re = ‖(t:H)‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) _]
    linarith only [g]
  have bound : δ*‖(t:H)‖ ≤ ‖b‖ := by
    by_cases hz : ‖(t:H)‖ = 0
    · simp [hz]
    apply le_of_mul_le_mul_right (a := ‖(t:H)‖) _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
    nlinarith only [low,cs]
  refine ⟨independentExcitation_nonneg _,?_⟩
  change δ*independentExcitation e ≤ ‖b‖^2
  nlinarith only [mul_le_mul_of_nonneg_left cs hδ.le,
    mul_le_mul_of_nonneg_right bound (norm_nonneg b)]

end QM.Dispersion
