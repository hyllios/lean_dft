/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Ensemble.Gaps
import DFT.Lattice.Bridge.Ensemble.Collision

/-!
# An isospectral family at fixed ensemble density

Mix the excited eigenvectors of the symmetric dimer with a relative
phase of π/2. This retains the diagonal imbalance of every eigenstate.
The Hamiltonians are general Hermitian operators on the singlet sector.

## Main results

* `Dimer.Mix.eigen` verifies the original spectrum.
* `Dimer.Mix.diag_zero` shows that all the stationary densities agree.
* `Dimer.Mix.weights_eq` gives the redistributed intensities.
-/

namespace DFT.Lattice.Bridge.Ensemble
namespace Dimer

noncomputable section
open Real Matrix QM.Finite HubbardDimer
open Complex (I)

structure Mix where
  c : ℝ
  s : ℝ
  unit : c^2 + s^2 = 1

namespace Mix

variable (m : Mix) {t : ℝ} (ht : 0 < t) (U : ℝ)

def vectors (v : Frame) : Fin 3 → EuclideanSpace ℂ (Fin 3) :=
  ![v 0, (m.c : ℂ) • v 1 + (I * m.s) • v 2, (I * m.s) • v 1 + (m.c : ℂ) • v 2]

private lemma ortho (v : Frame) : Orthonormal ℂ (m.vectors v) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  have he : (m.c : ℂ)^2 + (m.s : ℂ)^2 = 1 := by exact_mod_cast m.unit
  unfold vectors
  generalize hx : (m.c : ℂ) = x
  fin_cases i <;> fin_cases j <;>
    dsimp <;>
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      orthonormal_iff_ite.mp v.orthonormal] <;>
    norm_num [← hx] <;> ring_nf <;> rw [Complex.I_sq] <;> linear_combination he

def basis (v : Frame) : Frame :=
  OrthonormalBasis.mk (m.ortho v)
    ((m.ortho v).linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge

lemma basis_eq (v : Frame) (i : Fin 3) : m.basis v i = m.vectors v i := by simp [basis]

def ham (ht : 0 < t) (U : ℝ) : Mat :=
  ∑ i, (symE t U i : ℂ) • proj (m.basis (symBasis ht U) i)

lemma hermitian : (m.ham ht U).IsHermitian := by
  ext j k
  simp [ham, Matrix.sum_apply, proj, vecMulVec_apply, mul_comm]

theorem eigen (i : Fin 3) :
    m.ham ht U *ᵥ (m.basis (symBasis ht U) i).ofLp =
      (symE t U i : ℂ) • (m.basis (symBasis ht U) i).ofLp := by
  let v := m.basis (symBasis ht U)
  have he (j : Fin 3) : star (v j).ofLp ⬝ᵥ (v i).ofLp = if j = i then 1 else 0 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      orthonormal_iff_ite.mp v.orthonormal]
  change (∑ j, (symE t U j : ℂ) • proj (v j)) *ᵥ (v i).ofLp = _
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, proj, vecMulVec_mulVec, he]
  simp [ite_smul, v]

def element (ht : 0 < t) (U : ℝ) (i j : Fin 3) :=
  star (m.basis (symBasis ht U) i).ofLp ⬝ᵥ bias *ᵥ (m.basis (symBasis ht U) j).ofLp

private lemma in_basis (i j : Fin 3) :
    star (symBasis ht U i).ofLp ⬝ᵥ bias *ᵥ (symBasis ht U j).ofLp =
      !![(0 : ℂ),ionicAmp t U,0; ionicAmp t U,0,covAmp t U;
        0,covAmp t U,0] i j := by
  rw [symBasis_eq, symBasis_eq]
  exact probe_table t U i j

theorem diag_zero (i : Fin 3) : m.element ht U i i = 0 := by
  fin_cases i <;>
    simp [element, basis_eq, vectors, WithLp.ofLp_add, WithLp.ofLp_smul, star_smul,
      mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, in_basis] <;> ring

theorem weights_eq :
    Complex.normSq (m.element ht U 0 1) = ionicAmp t U ^ 2 * m.c^2 ∧
    Complex.normSq (m.element ht U 0 2) = ionicAmp t U ^ 2 * m.s^2 := by
  constructor <;>
    simp [element, basis_eq, vectors, WithLp.ofLp_add, WithLp.ofLp_smul, mulVec_add,
      mulVec_smul, dotProduct_add, dotProduct_smul, in_basis, Complex.normSq_ofReal] <;> ring

end Mix
end
end Dimer

end DFT.Lattice.Bridge.Ensemble
