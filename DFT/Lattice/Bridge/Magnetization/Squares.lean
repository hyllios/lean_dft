/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.SpinBreaking.FieldData

/-!
# Resolving the two polarized levels in a magnetic field

Keep the spin-up and spin-down triplet weights separate in the
energy excess. The signs of three real coefficients determine
which sectors can occur at the minimum.

## Main results

* `excess` splits the excess into four nonnegative terms.
* `lower` bounds all complex two-electron states.
-/

namespace DFT.Lattice.Bridge.Magnetization

noncomputable section
open Real SpinBreaking
open scoped ComplexConjugate

variable {t U h g : ℝ} {s : Sector}

def total (s : Sector) := ‖s.p‖ ^ 2 - ‖s.q‖ ^ 2

def energy (s : Sector) (t U h g : ℝ) := s.biased t U h - g * total s

def edge (t U h g : ℝ) := max (binding t U h) |g|

def middle (s : Sector) := s.ionic + ‖s.c‖ ^ 2 + ‖s.d‖ ^ 2

def loss (s : Sector) (t U h : ℝ) :=
  (U + binding t U h) * s.ionError (ionicRatio t U h) +
    binding t U h * (‖(s.c - s.d) - (tripletRatio t U h : ℂ) * (s.c + s.d)‖ ^ 2 / 2)

lemma weights (hs : s.unit) : middle s + ‖s.p‖ ^ 2 + ‖s.q‖ ^ 2 = 1 := by
  unfold Sector.unit Sector.neutral at hs
  unfold middle
  linarith

lemma coefficients (t U h g : ℝ) : 0 ≤ edge t U h g - binding t U h ∧
    0 ≤ edge t U h g - g ∧ 0 ≤ edge t U h g + g :=
  ⟨sub_nonneg.mpr (le_max_left _ _),
    sub_nonneg.mpr ((le_abs_self g).trans (le_max_right _ _)),
    neg_le_iff_add_nonneg.mp ((neg_le_abs g).trans (le_max_right _ _))⟩

lemma middle_nonneg (s : Sector) : 0 ≤ middle s := by
  unfold middle Sector.ionic
  positivity

lemma loss_nonneg (ht : 0 < t) (hu : 0 < U) (s : Sector) (h : ℝ) :
    0 ≤ loss s t U h := by
  have hp := binding_pos ht hu h
  unfold loss Sector.ionError
  positivity

theorem excess (ht : 0 < t) (hu : 0 < U) (hs : s.unit) (h g : ℝ) :
    energy s t U h g + edge t U h g = loss s t U h +
      (edge t U h g - binding t U h) * middle s +
      (edge t U h g - g) * ‖s.p‖ ^ 2 + (edge t U h g + g) * ‖s.q‖ ^ 2 := by
  have he := field_square ht hu h hs
  rw [Sector.spinError] at he
  unfold loss energy total
  linear_combination he - (edge t U h g - binding t U h) * weights hs

theorem lower (ht : 0 < t) (hu : 0 < U) (hs : s.unit) (h g : ℝ) :
    -edge t U h g ≤ energy s t U h g := by
  have ⟨ha,hb,hc⟩ := coefficients t U h g
  have hd := loss_nonneg ht hu s h
  have hh := middle_nonneg s
  rw [← sub_nonneg, sub_neg_eq_add,excess ht hu hs]
  positivity

end

end DFT.Lattice.Bridge.Magnetization
