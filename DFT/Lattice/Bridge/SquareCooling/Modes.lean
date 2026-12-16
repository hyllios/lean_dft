/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.ThermalSquare
import DFT.Lattice.Bridge.Ensemble.SquareSpectrum

/-!
# A real eigenbasis for two independent biases on the square

Split the six configurations into two triples by taking symmetric
and antisymmetric combinations of configurations 02 and 13.
The two triples have independent field parameters.

## Main results

* `gram` checks the real modes including degeneracies.
* `eigen` diagonalizes the original Hamiltonian at general biases.
-/

namespace DFT.Lattice.Bridge.SquareCooling

noncomputable section
open Real Matrix Filter Topology
open DFT.Lattice.HK DFT.Lattice.KohnSham.Thermal Square
open Ensemble.SquareGOK (radius radius_pos radius_sq)

variable {u a β : ℝ}

def field (u a : ℝ) : Fin 4 → ℝ := ![u+a,-u+a,-u-a,u-a]

def levels (u a : ℝ) : Fin 6 → ℝ :=
  ![4 - 2*radius u, 4 - 2*radius a, 4, 4, 4 + 2*radius a, 4 + 2*radius u]

def modes (u a : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, 1, radius u-u, radius u+u, 1, 0;
     radius a-a, 1, 0, 0, -1, -radius a-a;
     1, a, 0, 0, -a, 1;
     0, u, 1, -1, u, 0;
     radius a+a, -1, 0, 0, 1, -radius a+a;
     0, -1, radius u+u, radius u-u, -1, 0]

def mass (u a : ℝ) : Fin 6 → ℝ :=
  ![4*radius u^2, 4*radius a^2, 2*radius a^2, 2*radius u^2, 4*radius a^2, 4*radius u^2]

lemma mass_pos (u a : ℝ) (i : Fin 6) : 0 < mass u a i := by
  have ha := radius_pos a
  have hu := radius_pos u
  fin_cases i <;> norm_num [mass] <;> positivity

set_option maxHeartbeats 800000 in -- heartbeats: Each scalar product involves six coordinates and one quadratic relation.
theorem gram (u a : ℝ) (i j : Fin 6) :
    modes u a i ⬝ᵥ modes u a j = if i = j then mass u a i else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [modes,mass,dotProduct,Fin.sum_univ_succ] <;>
    ring_nf <;> simp only [radius_sq] <;> ring

def vector (u a : ℝ) (i : Fin 6) : EuclideanSpace ℝ (Fin 6) :=
  (√(mass u a i))⁻¹ • WithLp.toLp 2 (modes u a i)

lemma ortho (u a : ℝ) : Orthonormal ℝ (vector u a) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  rw [vector,vector,inner_smul_left,inner_smul_right,EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial,gram,starRingEnd_apply]
  by_cases he : j = i
  · subst j
    have hh := mass_pos u a i
    simp only [ite_true]
    field_simp
    rw [Real.sq_sqrt hh.le]
  · simp [he,Ne.symm he]

def basis (u a : ℝ) : Basis6 :=
  OrthonormalBasis.mk (ortho u a)
    ((ortho u a).linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge

lemma basis_apply (u a : ℝ) (i : Fin 6) : basis u a i = vector u a i := by simp [basis]

set_option maxHeartbeats 1600000 in -- heartbeats: Expand the six-by-six matrix once per row of each unnormalized mode.
lemma equations (u a : ℝ) (i : Fin 6) :
    hamN H0sq occ4 (field u a) *ᵥ modes u a i = levels u a i • modes u a i := by
  funext j
  fin_cases i <;> fin_cases j <;>
    norm_num [modes,levels,hamN,H0sq,field,occ4,mulVec,dotProduct,Fin.sum_univ_succ] <;>
    ring_nf <;> simp only [radius_sq] <;> ring

theorem eigen (u a : ℝ) (i : Fin 6) :
    hamN H0sq occ4 (field u a) *ᵥ (basis u a i).ofLp =
      levels u a i • (basis u a i).ofLp := by
  rw [basis_apply,vector,WithLp.ofLp_smul,WithLp.ofLp_toLp,mulVec_smul,equations,smul_comm]

end

end DFT.Lattice.Bridge.SquareCooling
