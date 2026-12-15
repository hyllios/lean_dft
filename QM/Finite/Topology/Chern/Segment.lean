/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Topology.Chern.Triangle
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous divided differences of a rank-one band

A line integral of the derivative extends the divided difference
jointly in the base point and the mesh spacing through zero.
-/

open Filter Set Matrix
open scoped Real Topology ComplexConjugate Matrix.Norms.Elementwise

namespace QM.Finite.Chern
noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Coordinates on the covering space of the Brillouin torus. -/
abbrev Plane := ℝ × ℝ

def e₁ : Plane := (1, 0)
def e₂ : Plane := (0, 1)

/-- Unit-periodic one-band projectors. The pointwise frame witnesses
have no regularity or compatibility requirement. -/
structure Band (P : Plane → Orb ι) : Prop where
  smooth : ContDiff ℝ 1 P
  periodic₁ : ∀ z, P (z + e₁) = P z
  periodic₂ : ∀ z, P (z + e₂) = P z
  frame : ∀ z, ∃ u : Column ι, uᴴ * u = 1 ∧ proj u = P z

variable {P : Plane → Orb ι}

/-- Averaged directional derivative along a segment. -/
def chord (P : Plane → Orb ι) (d z : Plane) (h : ℝ) :=
  ∫ t : ℝ in 0..1, fderiv ℝ P (z + t • (h • d)) d

theorem Band.chord_cont (hp : Band P) (d : Plane) :
    Continuous (fun p : Plane × ℝ => chord P d p.1 p.2) := by
  have hc := hp.smooth.continuous_fderiv (by simp)
  unfold chord
  fun_prop

theorem chord_zero (P : Plane → Orb ι) (d z : Plane) :
    chord P d z 0 = fderiv ℝ P z d := by
  simp [chord, intervalIntegral.integral_const]

private theorem segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Plane → E} (hp : ContDiff ℝ 1 f) (d z : Plane) (h : ℝ) :
    f (z + h • d) - f z = h • ∫ t : ℝ in 0..1, fderiv ℝ f (z + t • (h • d)) d := by
  have hd := hp.differentiable (by simp)
  have hc := hp.continuous_fderiv (by simp)
  have he (t : ℝ) : HasDerivAt (fun s : ℝ => f (z + s • (h • d)))
      (h • fderiv ℝ f (z + t • (h • d)) d) t := by
    have hl : HasDerivAt (fun s : ℝ => z + s • (h • d)) (h • d) t := by
      simpa only [one_smul] using (((hasDerivAt_id' t).smul_const (h • d)).const_add z)
    rw [← map_smul]
    exact HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => z + s • (h • d)) t
      (hd (z + t • (h • d))).hasFDerivAt hl
  have hi : Continuous (fun t : ℝ => h • fderiv ℝ f (z + t • (h • d)) d) := by fun_prop
  rw [← intervalIntegral.integral_smul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => he t) (hi.intervalIntegrable _ _),
    one_smul, zero_smul, add_zero]

theorem Band.chord_eq (hp : Band P) (d z : Plane) (h : ℝ) :
    P (z + h • d) - P z = h • chord P d z h :=
  segment hp.smooth d z h

end
end QM.Finite.Chern
