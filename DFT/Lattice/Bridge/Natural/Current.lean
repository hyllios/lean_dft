/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Natural.Inverse
import DFT.Lattice.Bridge.Natural.Flat

/-!
# Complex hopping fields at prescribed real data

A real test vector already enforces the real part of the inverse.
Imaginary perturbations of its covalent and odd components then
constrain the coefficient of the current.

## Main results

* `current_iff` shows that all supporting fields at real data are real.
-/

namespace DFT.Lattice.Bridge.Natural

noncomputable section
open Real Matrix
open scoped ComplexConjugate

def FullLower (h j k l : ℝ) : Prop :=
  ∀ s : State, 0 ≤ energy h k s - j*s.Y + l*s.mass

def FullSupports (x z h j k : ℝ) : Prop :=
  FullLower h j k (shift x z h k)

variable {h j k l x z a b c : ℝ}

lemma FullLower.test (hs : FullLower h j k l) (a b c r t : ℝ) :
    0 ≤ Q h k l a b c + (1+l)*r^2 + l*t^2 - 2*j*(r*b-c*t) := by
  have he := hs ⟨↑a,⟨b,t⟩,⟨c,r⟩⟩
  simp only [energy,State.P,State.V,State.W,State.cost,State.X,State.Y,State.Z,
    State.mass,innerR,Complex.sq_norm,Complex.normSq_apply,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im] at he
  unfold Q
  linarith

lemma FullLower.real (hs : FullLower h j k l) : Lower h k l := by
  apply lower_of_real
  intro a b c
  simpa using hs.test a b c 0 0

lemma FullLower.vanish (hs : FullLower h j k l) (he : Q h k l a b c = 0) :
    j*b = 0 ∧ j*c = 0 := by
  constructor
  · have hh (r : ℝ) : 0 ≤ (1+l)*(r*r) + 2*(j*b)*r + 0 := by
      linarith [hs.test a b c (-r) 0]
    have hi := discrim_le_zero hh
    unfold discrim at hi
    nlinarith
  · have hh (t : ℝ) : 0 ≤ l*(t*t) + 2*(j*c)*t + 0 := by
      linarith [hs.test a b c 0 t]
    have hi := discrim_le_zero hh
    unfold discrim at hi
    nlinarith

lemma null_vector (hr : R x z ≤ 1) (hs : Supports x z h k) :
    ∃ a : ℝ, Q h k (shift x z h k) a x z = 0 := by
  obtain ⟨p,hp⟩ : ∃ p, Optimal x z p := by
    rcases le_total (R x z) (edge z) with he|he
    · exact ⟨_,flat_optimal he⟩
    exact ⟨_,curved_optimal hr he⟩
  obtain ⟨ha,hb,hc,_⟩ := equations hs hp
  refine ⟨2*p,?_⟩
  unfold Q
  linear_combination -x*ha - z*hb - 2*p*hc

theorem current_iff (hr : R x z ≤ 1) :
    FullSupports x z h j k ↔ j = 0 ∧ Supports x z h k := by
  constructor
  · intro hs
    have hl : FullLower h j k (shift x z h k) := hs
    refine ⟨?_,hl.real⟩
    obtain ⟨a,ha⟩ := null_vector hr hl.real
    obtain ⟨hx,hz⟩ := hl.vanish ha
    by_contra hn
    obtain rfl := (mul_eq_zero.mp hx).resolve_left hn
    obtain rfl := (mul_eq_zero.mp hz).resolve_left hn
    have he : Q h k (shift 0 0 h k) 0 1 0 = 0 := by
      simp [Q,shift,ensembleCost,R,edge]
    exact hn (by simpa using (hl.vanish he).1)
  rintro ⟨rfl,hs⟩ s
  simpa using hs s

end

end DFT.Lattice.Bridge.Natural
