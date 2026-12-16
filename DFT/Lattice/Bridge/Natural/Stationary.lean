/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Natural.Support

/-!
# Stationarity of supporting fields

Test the quadratic form on real vectors. At a zero every coordinate
derivative vanishes. The argument also covers flat portions of the
ensemble functional by using the mean even doublon weight.

## Main results

* `equations` expresses the fields through the constrained point.
* `multiplier` determines the energy shift except at the pinned boundary.
-/

namespace DFT.Lattice.Bridge.Natural

noncomputable section
open Real Matrix
open scoped ComplexConjugate

def Q (h k l a b c : ℝ) :=
  (1+l)*(a^2+c^2)+l*b^2-2*h*a*b-2*k*a*c

variable {x z h k l a b c p : ℝ}

lemma Lower.real (hl : Lower h k l) (a b c : ℝ) : 0 ≤ Q h k l a b c := by
  have he := hl ⟨↑a,↑b,↑c⟩
  simp only [energy,State.cost,State.mass,State.P,State.V,State.W,State.X,State.Z,
    innerR,Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.conj_ofReal,← Complex.ofReal_mul,
    Complex.ofReal_re] at he
  unfold Q
  linarith

lemma Lower.nonnegative (hl : Lower h k l) : 0 ≤ l := by
  simpa [Q] using hl.real 0 1 0

private lemma flat_deriv {u v : ℝ} (he : ∀ r, 0 ≤ u * (r * r) + 2 * v * r + 0) : v = 0 := by
  have hh := discrim_le_zero he
  unfold discrim at hh
  nlinarith

lemma stationary (hl : Lower h k l) (he : Q h k l a b c = 0) :
    h*a = l*b ∧ k*a = (1+l)*c ∧ h*b+k*c = (1+l)*a := by
  unfold Q at he
  refine ⟨?_,?_,?_⟩
  · apply sub_eq_zero.mp
    apply flat_deriv (u := l)
    intro r
    have hh := hl.real a (b-r) c
    unfold Q at hh
    linarith
  · apply sub_eq_zero.mp
    apply flat_deriv (u := 1+l)
    intro r
    have hh := hl.real a b (c-r)
    unfold Q at hh
    linarith
  · apply sub_eq_zero.mp
    apply flat_deriv (u := 1+l)
    intro r
    have hh := hl.real (a-r) b c
    unfold Q at hh
    linarith

/-- Conditions on the optimal even doublon weight. -/
def Optimal (x z p : ℝ) : Prop :=
  R x z ≤ 4*p*(1-p) ∧ 4*p*ensembleCost x z = 4*p^2+z^2

lemma flat_optimal (he : R x z ≤ edge z) : Optimal x z (|z|/2) := by
  unfold Optimal
  rw [ensembleCost,ite_eq_left he]
  unfold edge at he
  constructor <;> linarith [sq_abs z]

lemma curved_optimal (hr : R x z ≤ 1) (he : edge z ≤ R x z) :
    Optimal x z (low x z) := by
  refine ⟨(root_identity hr).ge,?_⟩
  rw [contact hr he]
  rcases (R_pos x z).eq_or_lt with hp|hp
  · have hz : z = 0 := by unfold R at hp; nlinarith [sq_nonneg x]
    have hl : low x z = 0 := by simp [low,← hp]
    rw [hl]
    simp [hz]
  linarith [excess_eq hp hr,sq_abs z]

theorem equations (hs : Supports x z h k) (ho : Optimal x z p) :
    let l := shift x z h k
    h*(2*p) = l*x ∧ k*(2*p) = (1+l)*z ∧ h*x+k*z = (1+l)*(2*p) ∧
    l*(4*p*(1-p)-R x z) = 0 := by
  let l := shift x z h k
  have hq : Q h k l (2*p) x z + l*(4*p*(1-p)-R x z) = 0 := by
    unfold Q R
    dsimp only [l,shift]
    linarith [ho.2]
  have hp := hs.real (2*p) x z
  have hn := mul_nonneg hs.nonnegative (sub_nonneg.mpr ho.1)
  have he : Q h k l (2*p) x z = 0 := by unfold l at *; linarith
  obtain ⟨ha,hb,hc⟩ := stationary hs he
  exact ⟨ha,hb,hc,by simpa only [he,zero_add] using hq⟩

theorem multiplier (hs : Supports x z h k) (ho : Optimal x z p) :
    4*p^2-z^2 = shift x z h k * (4*p*(1-2*p)) := by
  obtain ⟨ha,hb,hc,hd⟩ := equations hs ho
  unfold R at hd
  linear_combination x*ha + z*hb - 2*p*hc - hd

end

end DFT.Lattice.Bridge.Natural
