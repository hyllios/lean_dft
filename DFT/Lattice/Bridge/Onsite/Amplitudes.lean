/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Onsite.Radii

/-!
# Local charge radii in a two by two amplitude table

The squared radius of the unnormalized reduced state equals
one quarter of its squared trace minus its determinant. Transposing
the table leaves both terms invariant.

## Main results

* `Table.radius_identity` evaluates the local charge radius.
* `Table.transpose_radius` expresses equality across the two sites.
-/

namespace DFT.Lattice.Bridge.Onsite

noncomputable section

structure Table where
  x : ℂ
  y : ℂ
  z : ℂ
  w : ℂ

namespace Table

def mass (c : Table) := ‖c.x‖^2 + ‖c.y‖^2 + ‖c.z‖^2 + ‖c.w‖^2
def delta (c : Table) := ‖c.z‖^2 + ‖c.w‖^2 - ‖c.x‖^2 - ‖c.y‖^2
def pair (c : Table) := star c.x * c.z + star c.y * c.w
def mean (c : Table) := (1 + c.delta) / 2
def flip (c : Table) : Table := ⟨c.x,c.z,c.y,c.w⟩
def empty : Table := ⟨0,0,0,0⟩

lemma mass_nonneg (c : Table) : 0 ≤ c.mass := by unfold mass; positivity

theorem radius_identity (c : Table) :
    radius c.mean c.pair ^ 2 = (c.mass / 2)^2 - ‖c.x*c.w - c.y*c.z‖^2 := by
  rw [radius_sq]
  simp only [mean, delta, mass, pair, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.star_def, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

lemma bound (c : Table) : radius c.mean c.pair ≤ c.mass / 2 := by
  nlinarith [c.radius_identity, c.mass_nonneg, sq_nonneg ‖c.x*c.w - c.y*c.z‖]

theorem transpose_radius (c : Table) :
    radius c.mean c.pair = radius c.flip.mean c.flip.pair := by
  have he : c.flip.mass = c.mass := by simp only [flip,mass]; ring
  have hs : radius c.mean c.pair ^ 2 = radius c.flip.mean c.flip.pair ^ 2 := by
    rw [radius_identity, radius_identity, he]
    simp [flip,mul_comm]
  exact (sq_eq_sq₀ (radius_nonneg _ _) (radius_nonneg _ _)).mp hs

end Table

end

end DFT.Lattice.Bridge.Onsite
