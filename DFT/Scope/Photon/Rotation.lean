/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Scope.Photon.Minimum

/-!
# Mixing two trial vectors while preserving quadratic sums

A common rotation acts on both electronic components and their lowered
vectors. Leaving out the rotation normalization gives polynomial formulas.

## Main results

* `turn_law` preserves mass, imbalance and energy sums up to a common factor.
* `turn_zero` puts both vectors on the same prescribed imbalance cone.
-/

namespace DFT.Scope.Photon

noncomputable section
open DFT.Scope.PhotonDimer Filter QM.ManyBody.BoseMode
open scoped InnerProductSpace Topology

def blend (a b : ℝ) (u v : Orbital) : Orbital where
  amp := a • u.amp + b • v.amp
  lower := a • u.lower + b • v.lower
  lower_apply n := by
    simp only [lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,Orbital.lower_apply]
    rw [smul_add,smul_comm a,smul_comm b]

def turn (a b : ℝ) (u v : State) : State :=
  (blend a b u.1 v.1,blend a b u.2 v.2)

lemma rotated_sq (a b : ℝ) (x y : Ladder) :
    ‖a • x + b • y‖^2 + ‖a • y + (-b) • x‖^2 =
      (a^2+b^2)*(‖x‖^2+‖y‖^2) := by
  simp only [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [real_inner_comm y x]
  ring

lemma blend_shift (a b g : ℝ) (x y : Orbital) :
    (blend a b x y).lower + g • (blend a b x y).amp =
      a • (x.lower + g • x.amp) + b • (y.lower + g • y.amp) := by
  dsimp only [blend]
  module

def cone (z : ℝ) (u : State) := imbalance u - z * mass u
def excess (t g e : ℝ) (u : State) := energy t g 0 0 u - e * mass u

theorem turn_law (t g e z a b : ℝ) (u v : State) :
    cone z (turn a b u v) + cone z (turn a (-b) v u) =
      (a^2+b^2)*(cone z u + cone z v) ∧
    excess t g e (turn a b u v) + excess t g e (turn a (-b) v u) =
      (a^2+b^2)*(excess t g e u + excess t g e v) := by
  have hm : mass (turn a b u v) + mass (turn a (-b) v u) = (a^2+b^2)*(mass u + mass v) := by
    simp only [mass,turn,blend]
    linarith only [rotated_sq a b u.1.amp v.1.amp,rotated_sq a b u.2.amp v.2.amp]
  have hi : imbalance (turn a b u v) + imbalance (turn a (-b) v u) =
      (a^2+b^2)*(imbalance u + imbalance v) := by
    simp only [imbalance,turn,blend]
    linarith only [rotated_sq a b u.1.amp v.1.amp,rotated_sq a b u.2.amp v.2.amp]
  constructor
  · unfold cone
    linear_combination hi - z*hm
  have hr (x y : State) :
      ‖(turn a b x y).1.amp - (turn a b x y).2.amp‖^2 =
        ‖a • (x.1.amp-x.2.amp) + b • (y.1.amp-y.2.amp)‖^2 := by
    simp only [turn,blend]
    congr 2
    module
  have hd : (turn a (-b) v u).1.amp - (turn a (-b) v u).2.amp =
      a • (v.1.amp-v.2.amp) + (-b) • (u.1.amp-u.2.amp) := by
    simp only [turn,blend]
    module
  have hp (s : State) : excess t g e s = t*‖s.1.amp-s.2.amp‖^2 +
      ‖s.1.lower + g • s.1.amp‖^2 + ‖s.2.lower + (-g) • s.2.amp‖^2 -
      (e+t)*mass s := by
    unfold excess
    linarith only [positive_form t g 0 s]
  rw [hp,hp,hp,hp,hr,hd]
  simp only [turn,blend_shift] at hm ⊢
  linear_combination
    t * rotated_sq a b (u.1.amp-u.2.amp) (v.1.amp-v.2.amp) +
    rotated_sq a b (u.1.lower + g • u.1.amp) (v.1.lower + g • v.1.amp) +
    rotated_sq a b (u.2.lower + (-g) • u.2.amp) (v.2.lower + (-g) • v.2.amp) -
    (e+t)*hm

theorem turn_zero {t g e z : ℝ} (h : ∀ s, cone z s = 0 → 0 ≤ excess t g e s)
    {u v : State} (hu : 0 < cone z u) (hv : cone z u + cone z v = 0) :
    0 ≤ excess t g e u + excess t g e v := by
  have hc : Continuous (fun b : ℝ => cone z (turn (1-b) b u v)) := by
    simp only [cone,imbalance,mass,turn,blend]
    fun_prop
  have hl : cone z (turn (1-1) 1 u v) ≤ 0 := by
    simpa [cone,imbalance,mass,turn,blend] using (show cone z v ≤ 0 by linarith)
  have hr : 0 ≤ cone z (turn (1-0) 0 u v) := by
    simpa [cone,imbalance,mass,turn,blend] using hu.le
  obtain ⟨b,_,hb⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1 by norm_num)
    hc.continuousOn ⟨hl,hr⟩
  have hp : 0 < (1-b)^2 + b^2 := by nlinarith [sq_nonneg (2*b-1)]
  obtain ⟨h1,h2⟩ := turn_law t g e z (1-b) b u v
  dsimp only at hb
  rw [hv,mul_zero,hb,zero_add] at h1
  apply nonneg_of_mul_nonneg_right _ hp
  rw [← h2]
  exact add_nonneg (h _ hb) (h _ h1)

end
end DFT.Scope.Photon
