/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.KohnSham.Transfer.Adjacent

/-!
# The cost of moving up to one electron

The two constrained minima agree throughout both neighboring
transfer intervals. Sharp total number requires correlating
the two sector changes.

## Main results

* `directions` gives the two affine pieces under either constraint.
* `corner` expresses the slope jump as a sum of fragment gaps.
-/

namespace DFT.Lattice.KohnSham.Transfer

noncomputable section
open Finset

variable {ι : Type*} [Fintype ι] {M N : ℕ} {a b μ ν e : ℝ}

variable {A : Data M} {B : Data N} {i j : Sector M} {k l : Sector N} {θ : ℝ}

def Both (A : Data M) (B : Data N) (a b e : ℝ) :=
  IsLeast (separate A B a b) e ∧ IsLeast (sharp A B a b) e

lemma move (A : Data M) (B : Data N) (i j : Sector M) (k l : Sector N)
    (h : num i + num k = num j + num l) (hθ : θ ∈ Set.Icc 0 1)
    (ha : Tilt num A (num i) (A i) a) (hb : Tilt num B (num k) (B k) b)
    (hj : A j = A i + a * (num j - num i)) (hl : B l = B k + b * (num l - num k)) :
    Both A B ((1-θ) * num i + θ * num j) ((1-θ) * num k + θ * num l)
      ((1-θ) * (A i + B k) + θ * (A j + B l)) := by
  have he := correlated A B i j k l h hθ
  have hm := independent_minimum (A := A) (B := B)
    (sectorChord A i j a ha hj hθ) (sectorChord B k l b hb hl hθ)
  rw [show (1-θ) * A i + θ * A j + ((1-θ) * B k + θ * B l) =
    (1-θ) * (A i + B k) + θ * (A j + B l) by ring] at hm
  exact ⟨hm,sharp_of_separate he hm⟩

theorem directions (h : Adjacent A i) (g : Adjacent B k) (hθ : θ ∈ Set.Icc 0 1) :
    Both A B (num i - θ) (num k + θ) (A i + B k - θ * (back h - ahead g)) ∧
    Both A B (num i + θ) (num k - θ) (A i + B k + θ * (ahead h - back g)) := by
  have hl := move A B i h.prev k g.succ (by rw [h.left,g.right]; ring) hθ h.lower g.upper
    (by rw [h.left]; ring) (by rw [g.right]; ring)
  have hr := move A B i h.succ k g.prev (by rw [h.right,g.left]; ring) hθ h.upper g.lower
    (by rw [h.right]; ring) (by rw [g.left]; ring)
  rw [h.left,g.right] at hl
  rw [h.right,g.left] at hr
  unfold back ahead
  constructor
  · convert hl using 1 <;> ring
  convert hr using 1 <;> ring

theorem corner (h : Adjacent A i) (g : Adjacent B k) :
    (ahead h - back g) - (back h - ahead g) =
      (ahead h - back h) + (ahead g - back g) ∧
    (0 < (ahead h - back g) - (back h - ahead g) ↔
      back h < ahead h ∨ back g < ahead g) := by
  refine ⟨by ring,?_⟩
  have hh := ordered h
  have hg := ordered g
  constructor
  · contrapose!
    rintro ⟨hl,hr⟩
    linarith
  rintro (he|he) <;> linarith

end

end DFT.Lattice.KohnSham.Transfer
