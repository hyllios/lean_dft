/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Topology.Chern.Segment

/-!
# Curvature from the two triangular traces

Antisymmetrization before taking the limit cancels the diagonal
terms without differentiating a frame.
-/

open Filter Set Matrix
open scoped Real Topology ComplexConjugate Matrix.Norms.Elementwise

namespace QM.Finite.Chern
noncomputable section

variable {ι : Type*} [Fintype ι]

variable {P : Plane → Orb ι}
/-- Imaginary part of the projected commutator. -/
def bracket (A B C : Orb ι) := (tri A B C).im - (tri A C B).im

/-- Berry curvature in the link orientation of `latticeChernNumber`. -/
def curvature (P : Plane → Orb ι) (z : Plane) :=
  bracket (P z) (fderiv ℝ P z e₁) (fderiv ℝ P z e₂)

theorem bracket_eq (A B C : Orb ι) :
    bracket A B C = (A * (B * C - C * B)).trace.im := by
  simp only [bracket, tri, Matrix.mul_sub, Matrix.mul_assoc, trace_sub, Complex.sub_im]

theorem Band.curvature_cont (hp : Band P) : Continuous (curvature P) := by
  have hc := hp.smooth.continuous_fderiv (by simp)
  have he := hp.smooth.continuous
  unfold curvature bracket tri
  fun_prop

private theorem flip (u v w : Column ι) :
    tri (proj u) (proj w) (proj v) = conj (tri (proj u) (proj v) (proj w)) := by
  rw [tri_proj, tri_proj, map_mul, map_mul, link_star u w, link_star v w, link_star u v]
  simp only [starRingEnd_self_apply]
  ring

private theorem doubled (hp : Band P) (x y z : Plane) :
    2 * (tri (P x) (P y) (P z)).im = bracket (P x) (P y - P x) (P z - P x) := by
  obtain ⟨u, hu, he⟩ := hp.frame x
  obtain ⟨v, _, hf⟩ := hp.frame y
  obtain ⟨w, _, hg⟩ := hp.frame z
  rw [← he, ← hf, ← hg, bracket, ← tri_sub hu, ← tri_sub hu, flip u v w, Complex.conj_im]
  ring

/-- Triangle along two displacements from the same base point. -/
def face (P : Plane → Orb ι) (d e z : Plane) (h : ℝ) :=
  tri (P z) (P (z + h • d)) (P (z + h • e))

/-- Continuous extension of the imaginary trace divided by the squared step. -/
def density (P : Plane → Orb ι) (d e z : Plane) (h : ℝ) :=
  bracket (P z) (chord P d z h) (chord P e z h) / 2

theorem Band.face_im (hp : Band P) (d e z : Plane) (h : ℝ) :
    (face P d e z h).im = h ^ 2 * density P d e z h := by
  have he := doubled hp z (z + h • d) (z + h • e)
  rw [hp.chord_eq, hp.chord_eq] at he
  simp only [bracket, tri, Matrix.mul_smul, Matrix.smul_mul, trace_smul,
    Complex.smul_im, smul_eq_mul] at he
  unfold face density bracket tri
  linarith only [he]

theorem Band.face_zero (hp : Band P) (d e z : Plane) : face P d e z 0 = 1 := by
  obtain ⟨u, hu, he⟩ := hp.frame z
  simpa only [face, zero_smul, add_zero, ← he] using tri_self hu

theorem Band.face_cont (hp : Band P) (d e : Plane) :
    Continuous (fun p : Plane × ℝ => face P d e p.1 p.2) := by
  have hc := hp.smooth.continuous
  unfold face tri
  fun_prop

theorem Band.density_cont (hp : Band P) (d e : Plane) :
    Continuous (fun p : Plane × ℝ => density P d e p.1 p.2) := by
  have hc := hp.smooth.continuous
  have hd := hp.chord_cont d
  have he := hp.chord_cont e
  unfold density bracket tri
  fun_prop

/-- Counterclockwise product of triangle traces. -/
def loop (P : Plane → Orb ι) (z : Plane) (h : ℝ) :=
  face P e₁ (e₁ + e₂) z h * face P (e₁ + e₂) e₂ z h

/-- Imaginary part per unit area with the singularity at zero removed. -/
def weight (P : Plane → Orb ι) (z : Plane) (h : ℝ) :=
  density P e₁ (e₁ + e₂) z h * (face P (e₁ + e₂) e₂ z h).re +
    (face P e₁ (e₁ + e₂) z h).re * density P (e₁ + e₂) e₂ z h

theorem Band.loop_im (hp : Band P) (z : Plane) (h : ℝ) :
    (loop P z h).im = h ^ 2 * weight P z h := by
  rw [loop, Complex.mul_im, hp.face_im, hp.face_im, weight]
  ring

theorem Band.loop_zero (hp : Band P) (z : Plane) : loop P z 0 = 1 := by
  rw [loop, hp.face_zero, hp.face_zero, one_mul]

theorem Band.weight_zero (hp : Band P) (z : Plane) : weight P z 0 = curvature P z := by
  simp only [weight, hp.face_zero, Complex.one_re, one_mul, mul_one, density, chord_zero,
    map_add, curvature, bracket, tri, Matrix.mul_add, Matrix.add_mul, trace_add, Complex.add_im]
  ring

theorem Band.loop_cont (hp : Band P) :
    Continuous (fun p : Plane × ℝ => loop P p.1 p.2) :=
  (hp.face_cont _ _).mul (hp.face_cont _ _)

theorem Band.weight_cont (hp : Band P) :
    Continuous (fun p : Plane × ℝ => weight P p.1 p.2) :=
  ((hp.density_cont _ _).mul (Complex.continuous_re.comp (hp.face_cont _ _))).add
    ((Complex.continuous_re.comp (hp.face_cont _ _)).mul (hp.density_cont _ _))

end
end QM.Finite.Chern
