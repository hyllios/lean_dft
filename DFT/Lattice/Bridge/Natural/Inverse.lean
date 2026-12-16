/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Natural.Stationary

/-!
# Inversion away from the flat regions

When both natural occupations are fractional and the ensemble
functional is curved, the two real fields are uniquely determined.
A sum of squares proves sufficiency without differentiating the
functional. At a pinned occupation the same equations are inconsistent
unless hopping coherence vanishes.

## Main results

* `interior_iff` gives the two inverse fields explicitly.
* `pinned` rules out a finite supporting field at a coherent pure orbital.
-/

namespace DFT.Lattice.Bridge.Natural

noncomputable section
open Real Matrix
open scoped ComplexConjugate

def rate (x z : ℝ) :=
  (4*low x z^2-z^2)/(4*low x z*(1-2*low x z))

def hopping (x z : ℝ) := rate x z*x/(2*low x z)

def potential (x z : ℝ) := (1+rate x z)*z/(2*low x z)

variable {x z h k l p : ℝ}

lemma lower_of_real (hr : ∀ a b c, 0 ≤ Q h k l a b c) : Lower h k l := by
  intro s
  have ha := hr s.u.re s.v.re s.w.re
  have hb := hr s.u.im s.v.im s.w.im
  simp only [energy,State.mass,State.cost,State.X,State.Z,innerR,
    State.P,State.V,State.W,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,
    Complex.conj_re,Complex.conj_im]
  unfold Q at ha hb
  linarith

lemma lower_squares (hp : 0 < p) (hl : 0 ≤ l)
    (hh : h * (2 * p) = l * x) (hk : k * (2 * p) = (1 + l) * z)
    (he : (1 + l) * (4 * p ^ 2) = l * x ^ 2 + (1 + l) * z ^ 2) : Lower h k l := by
  apply lower_of_real
  intro a b c
  have hi : (2*p)^2*Q h k l a b c =
      l*(2*p*b-x*a)^2+(1+l)*(2*p*c-z*a)^2 := by
    unfold Q
    linear_combination a^2*he - 4*p*a*b*hh - 4*p*a*c*hk
  apply nonneg_of_mul_nonneg_right _ (show 0 < (2*p)^2 by positivity)
  rw [hi]
  positivity

lemma sufficient (hp : 0 < p) (hl : 0 ≤ l)
    (hh : h * (2 * p) = l * x) (hk : k * (2 * p) = (1 + l) * z)
    (hm : 4 * p ^ 2 - z ^ 2 = l * (4 * p * (1 - 2 * p)))
    (hr : 4 * p * (1 - p) = R x z) (ho : Optimal x z p) :
    Supports x z h k := by
  have he : (1+l)*(4*p^2) = l*x^2+(1+l)*z^2 := by
    unfold R at hr
    linear_combination hm + l*hr
  have hs : shift x z h k = l := by
    unfold shift
    apply mul_left_cancel₀ (show 4*p ≠ 0 by positivity)
    linear_combination 2*x*hh + 2*z*hk - 2*he - ho.2 + hm
  rw [Supports,hs]
  exact lower_squares hp hl hh hk he

theorem interior_iff (hr : R x z < 1) (he : edge z < R x z) :
    Supports x z h k ↔ h = hopping x z ∧ k = potential x z := by
  have ho := outer hr.le he
  have hp : 0 < low x z := by linarith [abs_nonneg z]
  have hu : 0 < 1-2*low x z := by
    unfold low
    linarith [sqrt_pos.mpr (sub_pos.mpr hr)]
  have hn : 0 < 4*low x z*(1-2*low x z) := by positivity
  have hw := curved_optimal hr.le he.le
  constructor
  · intro hs
    have hl : shift x z h k = rate x z :=
      (eq_div_iff hn.ne').mpr (multiplier hs hw).symm
    obtain ⟨ha,hb,_⟩ := equations hs hw
    rw [hl] at ha hb
    exact ⟨(eq_div_iff (by positivity : 2*low x z ≠ 0)).mpr ha,
      (eq_div_iff (by positivity : 2*low x z ≠ 0)).mpr hb⟩
  rintro ⟨rfl,rfl⟩
  have hl : 0 ≤ rate x z :=
    div_nonneg (by nlinarith [sq_abs z,abs_nonneg z]) hn.le
  apply sufficient hp hl _ _ _ (root_identity hr.le) hw
  · exact div_mul_cancel₀ _ (by positivity)
  · exact div_mul_cancel₀ _ (by positivity)
  · exact (div_mul_cancel₀ _ hn.ne').symm

theorem pinned (hr : R x z = 1) (hx : x ≠ 0) : ¬ Supports x z h k := by
  intro hs
  have he := multiplier hs (curved_optimal hr.le ((edge_le z).trans hr.ge))
  have hl : low x z = 1/2 := by simp [low,hr]
  rw [hl] at he
  unfold R at hr
  nlinarith [sq_pos_of_ne_zero hx]

end

end DFT.Lattice.Bridge.Natural
