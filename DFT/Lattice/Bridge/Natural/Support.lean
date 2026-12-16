/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Natural.Search

/-!
# Support by a real one-body field

A field supports the data if its quadratic form on the whole
singlet sector is bounded below by the constrained value.
The normalization factor makes the test homogeneous.

## Main results

* `represented` identifies support with ground-state ensemble realization.
* `pure_iff` characterizes when a pure singlet has the same energy.
-/

namespace DFT.Lattice.Bridge.Natural

noncomputable section
open Real Matrix
open scoped ComplexConjugate

def energy (h k : ℝ) (s : State) := s.cost-h*s.X-k*s.Z

def shift (x z h k : ℝ) := h*x+k*z-ensembleCost x z

def Lower (h k l : ℝ) : Prop := ∀ s : State, 0 ≤ energy h k s + l*s.mass

def Supports (x z h k : ℝ) : Prop := Lower h k (shift x z h k)

def Realizes (x z h k : ℝ) : Prop :=
  ∃ m : Mix, m.fits x z ∧ ∀ s : State, m.avg (energy h k)*s.mass ≤ energy h k s

def Pure (x z h k : ℝ) : Prop :=
  ∃ v : State, v.fits x z ∧ ∀ s : State, energy h k v*s.mass ≤ energy h k s

variable {x z h k l : ℝ}

lemma State.mass_nonneg (s : State) : 0 ≤ s.mass := by
  unfold State.mass State.P State.V State.W
  positivity

lemma mean_field {m : Mix} (hm : m.fits x z) :
    m.avg (energy h k) = m.avg State.cost-h*x-k*z := by
  rw [← hm.1,← hm.2.2]
  simp only [Mix.avg,energy,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  simp only [mul_left_comm h,mul_left_comm k]

lemma support_of_upper (a : ℝ) (ha : ensembleCost x z - h*x - k*z ≤ a)
    (hu : ∀ s : State, a*s.mass ≤ energy h k s) : Supports x z h k := by
  intro s
  have he := (mul_le_mul_of_nonneg_right ha s.mass_nonneg).trans (hu s)
  unfold shift
  linarith

theorem represented (hr : R x z ≤ 1) : Supports x z h k ↔ Realizes x z h k := by
  constructor
  · intro hs
    obtain ⟨m,_,hm,hc⟩ := two_states hr
    refine ⟨m,hm,fun s => ?_⟩
    rw [mean_field hm,hc]
    have he := hs s
    unfold shift at he
    linarith
  rintro ⟨m,hm,ha⟩
  apply support_of_upper _ _ ha
  rw [mean_field hm]
  linarith [Mix.bound hm]

lemma pure_upper {v : State} (hv : v.fits x z) {m : Mix} (hm : m.fits x z)
    (ha : ∀ s : State, energy h k v*s.mass ≤ energy h k s) :
    v.cost ≤ m.avg State.cost := by
  have he := m.mono (f := fun _ => energy h k v) (g := energy h k) (fun s hs => by
    have hh := ha s
    rw [show s.mass = 1 from hs,mul_one] at hh
    exact hh)
  rw [m.avg_const,mean_field hm,energy,hv.2.1,hv.2.2.2] at he
  linarith

theorem pure_iff (hr : R x z ≤ 1) :
    Pure x z h k ↔ Supports x z h k ∧ ensembleCost x z = pureCost x z := by
  constructor
  · rintro ⟨v,hv,ha⟩
    obtain ⟨m,_,hm,hc⟩ := two_states hr
    have hi := pure_upper hv hm ha
    rw [hc] at hi
    have hn : (single v hv.1).fits x z := by
      simpa only [Mix.fits,single_avg] using hv.2
    have hf := Mix.bound hn
    rw [single_avg] at hf
    have ha' := (attained hr).1
    have hn' : (single _ ha'.1).fits x z := by
      simpa only [Mix.fits,single_avg] using ha'.2
    have hf' := Mix.bound hn'
    rw [single_avg,(attained hr).2] at hf'
    refine ⟨support_of_upper _ ?_ ha,le_antisymm hf' ((State.pure_bound hv).trans hi)⟩
    rw [energy,hv.2.1,hv.2.2.2]
    linarith
  rintro ⟨hs,he⟩
  obtain ⟨hv,hc⟩ := attained hr
  refine ⟨_,hv,fun s => ?_⟩
  have hh := hs s
  rw [shift,he] at hh
  rw [energy,hc,hv.2.1,hv.2.2.2]
  linarith

end

end DFT.Lattice.Bridge.Natural
