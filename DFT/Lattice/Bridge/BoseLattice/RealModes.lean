/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.BoseLattice.Rotation
import ForMathlib.Analysis.Matrix.DiagonalInverse

/-!
# Real orthogonal modes and their site weights

## Main results

* `real_modes` lifts an orthogonal eigenbasis of a real symmetric matrix.
* `Rotation.spectral_site` computes the diagonal of any spectral function.
-/

namespace DFT.Lattice.Bridge.BoseLattice.Paired

open QM.ManyBody.BoseMode Matrix
open scoped InnerProductSpace ComplexConjugate ComplexOrder
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Matrix.Spectral

/-- View the prescribed real symmetric hopping as a complex Hermitian matrix. -/
def complexify (T : Matrix ι ι ℝ) : Matrix ι ι ℂ := T.map Complex.ofRealHom

variable {T : Matrix ι ι ℝ} {H : Matrix ι ι ℂ} {e : ι → ℝ}

omit [Fintype ι] [DecidableEq ι] in
lemma hermitian_real (hT : T.IsSymm) : (complexify T).IsHermitian :=
  (isHermitian_iff_isSymm.mpr hT).map _ (by intro x; simp)

omit [Fintype ι] in
lemma diagonal_real (T : Matrix ι ι ℝ) (u : ι → ℝ) :
    complexify (T + diagonal u) = field (complexify T) u := by
  ext i j
  by_cases h : i = j <;> simp [complexify, field, h]

theorem real_modes (hT : T.IsSymm) :
    ∃ (ρ : Rotation ι) (e : ι → ℝ),
      complexify T * ρ.R = ρ.R * diagonal (fun i ↦ (e i : ℂ)) := by
  have ht := isHermitian_iff_isSymm.mpr hT
  let V : Matrix ι ι ℝ := ht.eigenvectorUnitary
  have hv : Vᵀ * V = 1 ∧ V * Vᵀ = 1 := by
    have he : star V = Vᵀ := by ext i j; simp
    rw [← he]
    exact ht.eigenvectorUnitary.property
  have hc : complexify Vᵀ = (complexify V)ᵀ := rfl
  have hm (A B : Matrix ι ι ℝ) : complexify (A * B) = complexify A * complexify B :=
    Matrix.map_mul
  have h1 : complexify (1 : Matrix ι ι ℝ) = 1 :=
    Matrix.map_one _ (map_zero Complex.ofRealHom) (map_one Complex.ofRealHom)
  obtain ⟨ρ, hr⟩ := lift_exists (complexify V) (by intro i j; simp [complexify])
    (by rw [← hc, ← hm, hv.1, h1]) (by rw [← hc, ← hm, hv.2, h1])
  refine ⟨ρ, ht.eigenvalues, ?_⟩
  rw [hr, ← hm]
  ext i j
  rw [Matrix.mul_diagonal]
  have he := congrFun (ht.mulVec_eigenvectorBasis j) i
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at he
  simp only [complexify, Matrix.map_apply, Matrix.mul_apply, V, ht.eigenvectorUnitary_apply,
    Complex.ofRealHom_eq_coe]
  rw [he, Complex.ofReal_mul, mul_comm]

namespace Rotation

variable (ρ : Rotation ι)

lemma column (h : H * ρ.R = ρ.R * diagonal fun i ↦ (e i : ℂ)) (j : ι) :
    H *ᵥ ρ.R.col j = (e j : ℂ) • ρ.R.col j := by
  funext i
  have he := congrArg (fun M : Matrix ι ι ℂ ↦ M i j) h
  rw [Matrix.mul_diagonal] at he
  simpa only [Matrix.mul_apply, mulVec, dotProduct, col_apply,
    Pi.smul_apply, smul_eq_mul, mul_comm (e j : ℂ)] using he

lemma in_spectrum (h : H * ρ.R = ρ.R * diagonal fun i ↦ (e i : ℂ)) (j : ι) :
    e j ∈ spectrum ℝ H := by
  rw [spectrum.mem_iff]
  intro hu
  have hz : ρ.R.col j = 0 := by
    apply Matrix.mulVec_injective_of_isUnit hu
    rw [Matrix.sub_mulVec, ρ.column h, Matrix.mulVec_zero, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mulVec, Matrix.one_mulVec, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact sub_self _
  have hn := congrArg (fun z ↦ ρ.Rᵀ *ᵥ z) hz
  rw [← mulVec_single_one, mulVec_mulVec, ρ.left, one_mulVec, mulVec_zero] at hn
  simpa using congrFun hn j

theorem spectral_site (hH : H.IsHermitian) (h : H * ρ.R = ρ.R * diagonal fun i ↦ (e i : ℂ))
    (f : ℝ → ℝ) (i : ι) :
    site (cfc f H) i = ∑ j, ‖ρ.R i j‖ ^ 2 * f (e j) := by
  have hc : cfc f H * ρ.R = ρ.R * diagonal (fun k ↦ (f (e k) : ℂ)) := by
    ext k j
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    have he := hH.cfc_mulVec_of_mulVec_eq (E := e j) (ρ.column h j) f
    change cfc f H *ᵥ ρ.R.col j = (f (e j) : ℂ) • ρ.R.col j at he
    simpa only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, col_apply,
      mul_comm (f (e j) : ℂ)] using congrFun he k
  have he : cfc f H = ρ.R * diagonal (fun k ↦ (f (e k) : ℂ)) * ρ.Rᵀ := by
    rw [← hc, Matrix.mul_assoc, ρ.right, Matrix.mul_one]
  rw [site, he, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_diagonal, transpose_apply, mul_right_comm]
  have heq := Complex.mul_conj (ρ.R i j)
  rw [ρ.real i j] at heq
  rw [heq, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_mul, Complex.ofReal_re]

end Rotation

end
end DFT.Lattice.Bridge.BoseLattice.Paired
