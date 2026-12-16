/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.Mesh
import QM.ManyBody.Lattice.MarshallGround

/-!
# Real modes of the complex periodic Hamiltonian

## Main results

* `grid_basis_eigen` gives real modes of the original complex grid Hamiltonian.
* `grid_count_real` identifies the counting functions, including multiplicity.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose

open MeasureTheory Set ForMathlib SturmLiouville DFT.Continuum.Line.GroundState
open DFT.Continuum.Torus.GroundState DFT.Lattice.Bridge.BoseLattice QM.ManyBody.Torus.Ring

variable {M : ℕ} [NeZero M] {β : ℝ}

open Matrix Matrix.Spectral QM.ManyBody.Marshall

/-- The real symmetric matrix underlying the fitted one-body Hamiltonian. -/
def realGrid (v : Fin M → ℝ) := (field (kinetic M) v).map Complex.re

lemma realGrid_hermitian (v : Fin M → ℝ) : (realGrid v).IsHermitian := by
  ext i j
  simpa [realGrid, conjTranspose_apply] using
    congrArg Complex.re ((hermitian kinetic_hermitian v).apply i j)

private lemma realGrid_complex (v : Fin M → ℝ) :
    complexMatrix (realGrid v) = field (kinetic M) v := by
  ext i j
  apply Complex.ext
  · rfl
  · simp [complexMatrix, realGrid, Matrix.Spectral.field, kinetic, diagonal_apply,
      apply_ite Complex.im, pow_two]

abbrev gridBasis (v : Fin M → ℝ) := (realGrid_hermitian v).eigenvectorBasis
abbrev gridLevel (v : Fin M → ℝ) := (realGrid_hermitian v).eigenvalues

lemma grid_basis_eigen (v : Fin M → ℝ) (k : Fin M) :
    field (kinetic M) v *ᵥ (fun i ↦ (gridBasis v k i : ℂ)) =
      (gridLevel v k : ℂ) • (fun i ↦ (gridBasis v k i : ℂ)) := by
  rw [← realGrid_complex]
  exact complexify_eigen ((realGrid_hermitian v).mulVec_eigenvectorBasis k)

lemma grid_orthogonal (v : Fin M → ℝ) (k l : Fin M) :
    ∑ i, gridBasis v k i * gridBasis v l i = if k = l then 1 else 0 := by
  simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, eq_comm (a := l) (b := k)]
    using (orthonormal_iff_ite.mp (gridBasis v).orthonormal l k)

private lemma complex_orthonormal (v : Fin M → ℝ) :
    Orthonormal ℂ (fun k ↦ WithLp.toLp 2 (fun i ↦ (gridBasis v k i : ℂ))) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, apply_ite Complex.ofReal,
    eq_comm (a := j) (b := i)]
    using congrArg Complex.ofReal (grid_orthogonal v j i)

def complexGridBasis (v : Fin M → ℝ) : OrthonormalBasis (Fin M) ℂ (EuclideanSpace ℂ (Fin M)) :=
  OrthonormalBasis.mk (complex_orthonormal v)
    ((complex_orthonormal v).linearIndependent.span_eq_top_of_card_eq_finrank'
      (finrank_euclideanSpace.symm)).ge

lemma complexGridBasis_apply (v : Fin M → ℝ) (i : Fin M) :
    (complexGridBasis v i).ofLp = fun j ↦ (gridBasis v i j : ℂ) := by
  simp [complexGridBasis, OrthonormalBasis.coe_mk]

lemma grid_trace (v : Fin M → ℝ) (f : ℝ → ℝ) :
    ∑ i, f ((hermitian kinetic_hermitian v).eigenvalues i) = ∑ i, f (gridLevel v i) := by
  let h := hermitian kinetic_hermitian v
  have H (i) : field (kinetic M) v *ᵥ (complexGridBasis v i).ofLp =
      (gridLevel v i : ℂ) • (complexGridBasis v i).ofLp := by
    rw [complexGridBasis_apply]
    exact grid_basis_eigen v i
  have he := (h.trace_cfc _ (basis_eigen h) f).symm.trans (h.trace_cfc _ H f)
  change (∑ i, (f (h.eigenvalues i) : ℂ)) = ∑ i, (f (gridLevel v i) : ℂ) at he
  simpa only [Complex.re_sum, Complex.ofReal_re] using congrArg Complex.re he

/-- Strict counting function for the complex matrix, with multiplicity. -/
def gridCount (v : Fin M → ℝ) (L : ℝ) : ℕ :=
  (Finset.univ.filter fun i ↦ (hermitian kinetic_hermitian v).eigenvalues i < L).card

lemma grid_count_real (v : Fin M → ℝ) (L : ℝ) :
    gridCount v L = (Finset.univ.filter fun i ↦ gridLevel v i < L).card := by
  have h := grid_trace v (fun x ↦ if x < L then 1 else 0)
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  unfold gridCount
  exact_mod_cast h

end DFT.Continuum.Torus.Bose
