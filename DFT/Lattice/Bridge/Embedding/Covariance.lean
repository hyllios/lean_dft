/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Matsubara
import QM.Finite.Ensemble.Response
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Unitary transport of finite-temperature one-particle data

A simultaneous change of Hamiltonian and observables preserves
thermal expectations and the two time orderings in the Matsubara
function. These identities include both endpoint conventions.

## Main results

* `thermal_transport` transports Gibbs expectations.
* `green_transport` transports the imaginary-time kernel.
-/

namespace DFT.Lattice.Bridge.Embedding

noncomputable section
open Matrix Real QM.Finite
open scoped InnerProductSpace
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def rotate (V X : Matrix ι ι ℂ) := V * X * Vᴴ
def thermal (H : Matrix ι ι ℂ) (β : ℝ) (X : Matrix ι ι ℂ) := trace (gibbs H β * X)

variable {V H K : Matrix ι ι ℂ} (hv : Vᴴ * V = 1) (hw : V * Vᴴ = 1)

include hv in
lemma rotate_mul (X Y : Matrix ι ι ℂ) : rotate V (X*Y) = rotate V X * rotate V Y := by
  simp only [rotate,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Vᴴ,hv,one_mul]

include hv in
lemma trace_rotate (X : Matrix ι ι ℂ) : trace (rotate V X) = trace X := by
  rw [rotate,Matrix.trace_mul_comm,← Matrix.mul_assoc,hv,one_mul]

omit [DecidableEq ι] in
lemma rotate_scalar (V X : Matrix ι ι ℂ) (c : ℂ) : rotate V (c • X) = c • rotate V X := by
  rw [rotate,Matrix.mul_smul,Matrix.smul_mul,rotate]

include hv hw

lemma rotate_exp (X : Matrix ι ι ℂ) :
    rotate V (NormedSpace.exp X) = NormedSpace.exp (rotate V X) :=
  (Matrix.exp_units_conj (⟨V,Vᴴ,hw,hv⟩ : (Matrix ι ι ℂ)ˣ) X).symm

lemma rotate_evolution (h : rotate V H = K) (A : Matrix ι ι ℂ) (τ : ℝ) :
    rotate V (heisIm H τ A) = heisIm K τ (rotate V A) := by
  simp only [heisIm_eq_exp,rotate_mul hv,rotate_exp hv hw,rotate_scalar,h]

variable (hH : H.IsHermitian) (hK : K.IsHermitian) (h : rotate V H = K)
include hH hK h

lemma rotate_gibbs (β : ℝ) : rotate V (gibbs H β) = gibbs K β := by
  have he : rotate V (boltzmann H β) = boltzmann K β := by
    rw [boltzmann_eq_exp hH,boltzmann_eq_exp hK,rotate_exp hv hw,rotate_scalar,h]
  have hz : partitionFn H β = partitionFn K β := by
    rw [partitionFn,partitionFn,← he,trace_rotate hv]
  rw [gibbs,gibbs,rotate_scalar,he,hz]

theorem thermal_transport (β : ℝ) (X : Matrix ι ι ℂ) :
    thermal H β X = thermal K β (rotate V X) := by
  rw [thermal,thermal,← rotate_gibbs hv hw hH hK h,← rotate_mul hv,trace_rotate hv]

theorem green_transport (β τ : ℝ) (A B : Matrix ι ι ℂ) :
    matsubaraGreen H β (-1) A B τ =
      matsubaraGreen K β (-1) (rotate V A) (rotate V B) τ := by
  have hg := rotate_gibbs hv hw hH hK h β
  have he := rotate_evolution hv hw h A τ
  rw [matsubaraGreen,matsubaraGreen,← hg,← he]
  simp only [← rotate_mul hv,trace_rotate hv]

end

end DFT.Lattice.Bridge.Embedding
