/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Magnetization.Strict

/-!
# All four spin populations on and off the plateau

The charge stays fixed at one on both sites. The spin populations
also measure the fraction of the state remaining in the central
sector at a level crossing.

## Main results

* `middle_weight` computes the remaining weight.
* `populations` evaluates all four diagonal occupations.
-/

namespace DFT.Lattice.Bridge.Magnetization

noncomputable section
open Real SpinBreaking
open scoped ComplexConjugate

variable {t U h g : ℝ} {s : Sector}

def leftUp (s : Sector) := ‖s.a‖ ^ 2 + ‖s.c‖ ^ 2 + ‖s.p‖ ^ 2
def leftDown (s : Sector) := ‖s.a‖ ^ 2 + ‖s.d‖ ^ 2 + ‖s.q‖ ^ 2
def rightUp (s : Sector) := ‖s.b‖ ^ 2 + ‖s.d‖ ^ 2 + ‖s.p‖ ^ 2
def rightDown (s : Sector) := ‖s.b‖ ^ 2 + ‖s.c‖ ^ 2 + ‖s.q‖ ^ 2

lemma single_sign (ht : 0 < t) (hu : 0 < U) (hs : s.unit)
    (he : energy s t U h g = -edge t U h g) : s.p = 0 ∨ s.q = 0 := by
  obtain ⟨_,_,hp,hq⟩ := (ground ht hu hs).mp he
  have hh := (binding_pos ht hu h).trans_le (le_max_left _ |g|)
  by_contra! hn
  unfold edge at *
  linarith [hp.resolve_right hn.1,hq.resolve_right hn.2]

theorem middle_weight (ht : 0 < t) (hu : 0 < U) (hs : s.unit)
    (he : energy s t U h g = -edge t U h g) :
    middle s = 1 - |total s| := by
  have hh := weights hs
  rcases single_sign ht hu hs he with hz|hz
  · simp [total,hz] at hh ⊢
    linarith
  simp [total,hz] at hh ⊢
  linarith

lemma moment_family (t U h : ℝ) (z p q : ℂ) :
    (family t U h z p q).moment = middle (family t U h z p q) * staggered t U h := by
  rw [family_mass]
  change (fieldRay t U h z).moment = _
  rw [ray_moment,staggered]
  have hp := mix_positive t U h
  field_simp
  ring

theorem populations (ht : 0 < t) (hu : 0 < U) (hs : s.unit)
    (he : energy s t U h g = -edge t U h g) :
    s.left = 1 ∧ s.right = 1 ∧ s.moment = (1 - |total s|) * staggered t U h ∧
    leftUp s = (1 + total s + s.moment) / 2 ∧ leftDown s = (1 - total s - s.moment) / 2 ∧
    rightUp s = (1 + total s - s.moment) / 2 ∧ rightDown s = (1 - total s + s.moment) / 2 := by
  obtain ⟨z,hz⟩ := ((ground ht hu hs).mp he).1
  have hm : s.moment = (1 - |total s|) * staggered t U h := by
    rw [← middle_weight ht hu hs he,hz,moment_family]
  have ha : s.a = s.b := by rw [hz]; rfl
  refine ⟨?_,?_,hm,?_,?_,?_,?_⟩ <;>
    simp only [Sector.unit,Sector.left,Sector.right,Sector.ionic,Sector.neutral,
      leftUp,leftDown,rightUp,rightDown,total,Sector.moment,ha] at hs ⊢ <;> linarith

end

end DFT.Lattice.Bridge.Magnetization
