/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Fractional.Fragments

/-!
# Exact charge-transfer curve before optimizing the site charge

For separated sites the energy depends on a joint probability only
through the two marginal laws. Minimize each interaction at fixed
charge and combine the optimizers.

## Main results

* `fixed_charge` gives the energy at any allowed lower-site charge.
-/

namespace DFT.Lattice.Bridge.Fractional

noncomputable section
open Real

variable {t U θ ν : ℝ}

variable {x y z a b Δ : ℝ}

def Fits (P : Joint) (x y : ℝ) :=
  up (low P) + up (high P) = x ∧ down (low P) + down (high P) = y

def cost (U Δ : ℝ) (P : Joint) :=
  Δ * (size (high P) - size (low P)) + U * (pairs (low P) + pairs (high P))

def curve (U Δ n z : ℝ) :=
  Δ * (n - 2 * z) + U * (least z + least (n-z))

lemma totals {P : Joint} (h : Fits P x y) :
    size (low P) + size (high P) = x + y := by
  unfold size
  linarith [h.1,h.2]

lemma available {P : Joint} (h : Fits P x y) :
    x + y - capacity x y ≤ size (low P) ∧ size (low P) ≤ capacity x y := by
  obtain ⟨hl,hm,_⟩ := bounds (low P)
  obtain ⟨hr,hs,_⟩ := bounds (high P)
  have he : size (high P) ≤ capacity x y :=
    add_le_add (le_min (by linarith [h.1,hl.1] : up (high P) ≤ x) hr.2)
      (le_min (by linarith [h.2,hm.1] : down (high P) ≤ y) hs.2)
  exact ⟨by linarith [totals h],
    add_le_add (le_min (by linarith [h.1,hr.1] : up (low P) ≤ x) hl.2)
      (le_min (by linarith [h.2,hs.1] : down (low P) ≤ y) hm.2)⟩

lemma lower_curve {P : Joint} (h : Fits P x y) (hu : 0 ≤ U) (Δ : ℝ) :
    curve U Δ (x + y) (size (low P)) ≤ cost U Δ P := by
  rw [curve,cost,← totals h,add_sub_cancel_left,
    show size (low P) + size (high P) - 2 * size (low P) =
      size (high P) - size (low P) by ring]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (bounds _).2.2.1 (bounds _).2.2.1) hu)

lemma joint_min (h : Valid x y) (hl : x + y - capacity x y ≤ z)
    (hr : z ≤ capacity x y) (U Δ : ℝ) :
    ∃ P : Joint, Fits P x y ∧ size (low P) = z ∧ cost U Δ P = curve U Δ (x + y) z := by
  obtain ⟨a,b,he,ha,hb,hc,hd⟩ := allocation h hl hr
  obtain ⟨L,h1,h2,h3⟩ := (atom_range _ _ _).mpr ⟨le_rfl,feasible ha hb⟩
  obtain ⟨R,h4,h5,h6⟩ := (atom_range _ _ _).mpr ⟨le_rfl,feasible hc hd⟩
  obtain ⟨P,hp,hq⟩ := independent L R
  refine ⟨P,?_,?_,?_⟩
  · rw [Fits,hp,hq,h1,h2,h4,h5]
    constructor <;> ring
  · rw [hp,size,h1,h2,he]
  rw [cost,hp,hq,size,size,h1,h2,h3,h4,h5,h6,he,
    show x-a + (y-b) = x + y-z by linarith,curve]
  ring

theorem fixed_charge (h : Valid x y) (hu : 0 ≤ U) (hl : x + y - capacity x y ≤ z)
    (hr : z ≤ capacity x y) (Δ : ℝ) :
    IsLeast {e | ∃ P : Joint, Fits P x y ∧ size (low P) = z ∧ cost U Δ P = e}
      (curve U Δ (x + y) z) := by
  refine ⟨joint_min h hl hr U Δ,?_⟩
  rintro e ⟨P,hp,rfl,rfl⟩
  exact lower_curve hp hu Δ

end

end DFT.Lattice.Bridge.Fractional
