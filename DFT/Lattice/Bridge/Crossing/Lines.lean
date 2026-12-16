/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Crossing.Splitting
import DFT.Lattice.Bridge.Ensemble.Pole

/-!
# Conservation of oscillator strength and a moving zero

For the even trimer probe the total oscillator strength is fixed by
the bare single excitation. The zero shifts from the squared energy
of the uncoupled double by a term quadratic in the scattering.

## Main results

* `strength_sum` gives the conserved strength.
* `zero_formula` and `residue_formula` eliminate the square roots.
-/

namespace DFT.Lattice.Bridge.Crossing

noncomputable section
open Real Ensemble

def lines (g x : ℝ) : TwoLines where
  A := lower g x ^ 2
  B := upper g x ^ 2
  S := 2 * lower g x * loWeight g x
  T := 2 * upper g x * hiWeight g x

def product (g x : ℝ) := 4 + 4*x - g^2
def pole (g x : ℝ) := product g x * (1+x)
def constant (g x : ℝ) := g^2 * (3+x) / 8
def residue (g x : ℝ) := product g x * g^2 * (2+x)^2 / 8

variable {g x : ℝ}

theorem active (hg : 0 < g) (hx : radius g x < 2 + x) : (lines g x).Active := by
  obtain ⟨hl,hu⟩ := both_positive hg x
  have hp : 0 < lower g x := sub_pos.mpr hx
  have he : lower g x < upper g x := by linarith [(repulsion hg x).1]
  have hq := hp.trans he
  exact ⟨pow_lt_pow_left₀ he hp.le (by decide), by simp only [lines]; positivity,
    by simp only [lines]; positivity⟩

lemma product_eq (g x : ℝ) : lower g x * upper g x = product g x := by
  unfold lower upper product
  nlinarith [radius_sq g x]

lemma sum_eq (g x : ℝ) :
    (lines g x).A + (lines g x).B = 4 + pole g x + 8 * constant g x := by
  simp only [lines, lower, upper, pole, product, constant]
  nlinarith [radius_sq g x]

theorem strength_sum (hg : 0 < g) (x : ℝ) :
    (lines g x).S + (lines g x).T = 8 := by
  have hr := radius_pos hg x
  simp only [lines, lower, upper, loWeight, hiWeight]
  field_simp
  ring

theorem zero_formula (hg : 0 < g) (x : ℝ) : (lines g x).zero = pole g x := by
  have hr := radius_pos hg x
  have h : upper g x * loWeight g x + lower g x * hiWeight g x = 4*(1+x) := by
    unfold upper loWeight lower hiWeight
    field_simp
    ring
  rw [TwoLines.zero, strength_sum hg]
  calc
    _ = lower g x * upper g x *
        (upper g x * loWeight g x + lower g x * hiWeight g x) / 4 := by
      simp only [lines]
      ring
    _ = _ := by rw [product_eq, h, pole]; ring

theorem between (hg : 0 < g) (hx : radius g x < 2 + x) :
    lower g x ^ 2 < pole g x ∧ pole g x < upper g x ^ 2 := by
  rw [← zero_formula hg]
  exact (lines g x).between (active hg hx)

lemma residue_eq (g x : ℝ) :
    (pole g x - (lines g x).A) * ((lines g x).B - pole g x) = 8 * residue g x := by
  have he : (lines g x).A * (lines g x).B = product g x ^ 2 := by
    simp only [lines, ← mul_pow, product_eq]
  calc
    _ = pole g x * ((lines g x).A + (lines g x).B) -
        (lines g x).A * (lines g x).B - pole g x ^ 2 := by ring
    _ = _ := by rw [he, sum_eq]; unfold pole constant residue product; ring

theorem residue_formula (hg : 0 < g) (hx : radius g x < 2 + x) :
    (lines g x).residue = residue g x ∧ 0 < residue g x := by
  obtain ⟨hl,hu⟩ := between hg hx
  constructor
  · rw [TwoLines.residue, zero_formula hg, strength_sum hg, residue_eq]
    ring
  · have he := residue_eq g x
    have hp : 0 < (pole g x - (lines g x).A) * ((lines g x).B - pole g x) :=
      mul_pos (sub_pos.mpr hl) (sub_pos.mpr hu)
    linarith

end

end DFT.Lattice.Bridge.Crossing
