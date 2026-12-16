/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Fractional.Surface

/-!
# The complete fractional charge and spin surface of separated sites

Maximal transfer is possible below the threshold. Above it,
reduce the transfer by exactly the excess double occupation.
At the threshold all intermediate transfers minimize too.

## Main results

* `minimum` gives the energy at all fractional populations.
* `coexist` realizes the degenerate interval at equality.
-/

namespace DFT.Lattice.Bridge.Fractional

noncomputable section
open Real

variable {t U θ ν : ℝ}

variable {x y z a b Δ : ℝ}

def energies (U Δ x y : ℝ) :=
  {e | ∃ P : Joint, Fits P x y ∧ cost U Δ P = e}

def Optimum (U Δ x y z : ℝ) :=
  ∃ P : Joint, Fits P x y ∧ size (low P) = z ∧
    cost U Δ P = surface U Δ (x + y) (capacity x y)

lemma opt_of_curve (h : Valid x y) (hl : (x + y) / 2 ≤ z) (hr : z ≤ capacity x y)
    (he : curve U Δ (x + y) z = surface U Δ (x + y) (capacity x y)) :
    Optimum U Δ x y z := by
  obtain ⟨P,hp,hq,hc⟩ := joint_min h (by linarith [(cap_bounds h).1]) hr U Δ
  exact ⟨P,hp,hq,hc.trans he⟩

theorem maximal (h : Valid x y) (hc : U ≤ 2 * Δ) :
    Optimum U Δ x y (capacity x y) :=
  opt_of_curve h (cap_bounds h).1 le_rfl (pay_pairs hc (cap_bounds h).1)

theorem reduced (h : Valid x y) (hc : 2 * Δ ≤ U) :
    Optimum U Δ x y (min (capacity x y) (threshold (x + y))) :=
  opt_of_curve h (le_min (cap_bounds h).1 (threshold_ge _)) (min_le_left _ _)
    (pay_bias hc (cap_bounds h).1)

theorem coexist (h : Valid x y) (hc : U = 2 * Δ)
    (hl : min (capacity x y) (threshold (x + y)) ≤ z) (hr : z ≤ capacity x y) :
    Optimum U Δ x y z := by
  have hh := (le_min (cap_bounds h).1 (threshold_ge _)).trans hl
  apply opt_of_curve h hh hr
  rcases min_le_iff.mp hl with ha|ha
  · rw [le_antisymm hr ha]
    exact pay_pairs hc.le (cap_bounds h).1
  rw [expand U Δ _ _ (capacity x y),surface,high_charge hh,min_eq_left hc.le,
    max_eq_left (sub_nonneg.mpr ha),max_eq_left (sub_nonneg.mpr (ha.trans hr)),hc]
  ring

theorem minimum (h : Valid x y) (hu : 0 ≤ U) (hd : 0 ≤ Δ) :
    IsLeast (energies U Δ x y) (surface U Δ (x + y) (capacity x y)) := by
  constructor
  · have hh : ∃ z, Optimum U Δ x y z := by
      rcases le_total U (2 * Δ) with hc|hc
      · exact ⟨_,maximal h hc⟩
      exact ⟨_,reduced h hc⟩
    obtain ⟨_,P,hp,_,he⟩ := hh
    exact ⟨P,hp,he⟩
  rintro e ⟨P,hp,rfl⟩
  exact (surface_le hu hd _ (available hp).2).trans (lower_curve hp hu Δ)

end

end DFT.Lattice.Bridge.Fractional
