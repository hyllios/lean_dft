/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Topology.LatticeChern
import Mathlib.Analysis.Matrix.Normed

/-!
# Gauge-free triangular overlaps

Split each oriented square along the diagonal. The positive real
factor relating the two triangles to the link ratio drops out of
the principal argument.
-/

open Filter Set Matrix
open scoped Real Topology ComplexConjugate Matrix.Norms.Elementwise

namespace QM.Finite.Chern
noncomputable section

variable {ι : Type*} [Fintype ι]

/-- A one-band frame. -/
abbrev Column (ι : Type*) := Matrix ι (Fin 1) ℂ

/-- Orbital matrices. -/
abbrev Orb (ι : Type*) := Matrix ι ι ℂ

/-- Projector represented by a normalized column. -/
def proj (u : Column ι) := u * uᴴ

/-- Scalar link between two columns. -/
def link (u v : Column ι) : ℂ := (uᴴ * v) 0 0

/-- Oriented trace product for three vertices. -/
def tri (A B C : Orb ι) := (A * B * C).trace

/-- Product of the two triangular invariants. -/
def square (A B C D : Orb ι) := tri A B C * tri A C D

/-- Counterclockwise plaquette ratio, starting along the first coordinate. -/
def ratio (u v w z : Column ι) := link u v * link v w / (link z w * link u z)

theorem link_star (u v : Column ι) : link v u = conj (link u v) := by
  have he : vᴴ * u = (uᴴ * v)ᴴ := by simp
  unfold link
  rw [he]
  rfl

theorem link_self {u : Column ι} (hu : uᴴ * u = 1) : link u u = 1 := by
  rw [link, hu, Matrix.one_apply_eq]

theorem tri_proj (u v w : Column ι) :
    tri (proj u) (proj v) (proj w) = link u v * link v w * link w u := by
  unfold tri proj
  rw [← Matrix.mul_assoc _ w, trace_mul_comm _ wᴴ]
  have he : wᴴ * (u * uᴴ * (v * vᴴ) * w) = (wᴴ * u) * (uᴴ * v) * (vᴴ * w) := by
    simp only [Matrix.mul_assoc]
  rw [he, trace_fin_one, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton,
    Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton]
  unfold link
  simp only [Fin.default_eq_zero]
  ring

theorem tri_self {u : Column ι} (hu : uᴴ * u = 1) :
    tri (proj u) (proj u) (proj u) = 1 := by
  rw [tri_proj, link_self hu, one_mul, one_mul]

theorem tri_sub {u : Column ι} (hu : uᴴ * u = 1) (v w : Column ι) :
    (tri (proj u) (proj v) (proj w)).im =
      (tri (proj u) (proj v - proj u) (proj w - proj u)).im := by
  have he (z : Column ι) : tri (proj u) (proj z) (proj u) = ↑(Complex.normSq (link u z)) := by
    rw [tri_proj, link_self hu, mul_one, link_star u z, Complex.mul_conj]
  have hf (z : Column ι) : tri (proj u) (proj u) (proj z) = ↑(Complex.normSq (link u z)) := by
    rw [tri_proj, link_self hu, one_mul, link_star u z, Complex.mul_conj]
  have hd (A B C : Orb ι) : tri A (B - A) (C - A) =
      tri A B C - tri A A C - (tri A B A - tri A A A) := by
    simp only [tri, Matrix.mul_sub, Matrix.sub_mul, trace_sub]
  rw [hd, hf, he, tri_self hu]
  simp

theorem square_phase (u v w z : Column ι)
    (h : 0 < (square (proj u) (proj v) (proj w) (proj z)).re) :
    link u v ≠ 0 ∧ link v w ≠ 0 ∧ link z w ≠ 0 ∧ link u z ≠ 0 ∧
    Complex.arg (ratio u v w z) =
      Complex.arg (square (proj u) (proj v) (proj w) (proj z)) := by
  have he : square (proj u) (proj v) (proj w) (proj z) =
      link u v * link v w * conj (link z w * link u z) * ↑(Complex.normSq (link u w)) := by
    rw [square, tri_proj, tri_proj, link_star u w, link_star z w, link_star u z,
      map_mul, Complex.normSq_eq_conj_mul_self]
    ring
  rw [he] at h ⊢
  have ha : link u v ≠ 0 := by intro hh; simp [hh] at h
  have hb : link v w ≠ 0 := by intro hh; simp [hh] at h
  have hc : link z w ≠ 0 := by intro hh; simp [hh] at h
  have hd : link u z ≠ 0 := by intro hh; simp [hh] at h
  have hf : link u w ≠ 0 := by intro hh; simp [hh] at h
  refine ⟨ha, hb, hc, hd, ?_⟩
  let d := link z w * link u z
  have hp : d ≠ 0 := mul_ne_zero hc hd
  rw [Complex.arg_mul_real (Complex.normSq_pos.mpr hf), ← Complex.arg_mul_real
    (Complex.normSq_pos.mpr hp) (ratio u v w z), Complex.normSq_eq_conj_mul_self]
  apply congrArg Complex.arg
  unfold d ratio
  field_simp

end
end QM.Finite.Chern
