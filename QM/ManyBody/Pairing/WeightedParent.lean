/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Pairing.WeightedModes

/-!
# Changing quasiparticle energies at a prescribed vacuum

A positive weight commuting with the generalized projector can be
used to change the excitation energies. The empty modes still have
the same span. A particle-hole even weight factors out of the
commutator generator.

## Main results

* `weighted_parent` constructs a simple quadratic parent with the given weight.
-/

namespace QM.ManyBody.Nambu

noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

variable {M : ℕ}
local notation "I" => Fin M ⊕ Fin M
local notation "Mat" => Matrix (I) (I) ℂ
local notation "Op" => FockOp M

private lemma formula {G D V : Mat} (hv : V * Vᴴ = (1 - G) * D) (hc : Compatible G)
    (hs : ∀ i j, D i j = D j.swap i.swap) (hm : D * G = G * D) :
    generator (penalty V Finset.univ) = (1 - (2 : ℂ) • G) * D := by
  have he : ((1-G)*D)ᵀ.submatrix Sum.swap Sum.swap = G*D := by
    have hd : Dᵀ.submatrix Sum.swap Sum.swap = D := by ext i j; exact (hs i j).symm
    rw [transpose_mul, submatrix_mul _ _ _ _ _ (show Function.Bijective
        (Sum.swap : (I) → (I)) from (Equiv.sumComm _ _).bijective),
      hd, transpose_sub, submatrix_sub, transpose_one]
    change D * ((1 : Mat).submatrix Sum.swap Sum.swap - Gᵀ.submatrix Sum.swap Sum.swap) = G * D
    rw [← complement hc]
    rw [show (1 : Mat).submatrix Sum.swap Sum.swap = 1 from
      submatrix_one_equiv (Equiv.sumComm _ _), sub_sub_cancel, hm]
  ext i j
  rw [generator_penalty, hv, show ((1-G)*D) j.swap i.swap = (G*D) i j from
    congrFun (congrFun he i) j]
  rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, two_smul]
  simp only [Matrix.sub_apply, Matrix.add_apply]
  abel

theorem weighted_parent {G D : Mat} (hh : G.IsHermitian) (hi : G * G = G) (hc : Compatible G)
    (hd : D.PosDef) (hs : ∀ i j, D i j = D j.swap i.swap) (hm : D * G = G * D) :
    ∃ (H : Op) (Ψ : Fock M), QuadraticFermion H ∧ H.PosSemidef ∧
      generator H = (1 - (2 : ℂ) • G) * D ∧ ‖Ψ‖ = 1 ∧ generalizedRDM (fockDensity Ψ) = G ∧
      H *ᵥ Ψ.ofLp = 0 ∧ ∀ y, H *ᵥ y = 0 → ∃ z : ℂ, y = z • Ψ.ofLp := by
  let S := CFC.sqrt D
  let V := (1-G)*S
  have hS : Sᴴ = S := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg D)
  have he : S*S = D := CFC.sqrt_mul_sqrt_self _ hd.posSemidef.nonneg
  have hv : V * Vᴴ = (1-G)*D := by
    unfold V
    rw [conjTranspose_mul, hS, conjTranspose_sub, conjTranspose_one, hh.eq,
      Matrix.mul_assoc, ← Matrix.mul_assoc S, he, Matrix.mul_sub D, Matrix.mul_one, hm,
      show D - G * D = (1-G)*D by rw [Matrix.sub_mul, Matrix.one_mul]]
    rw [← Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub G, Matrix.mul_one,
      hi, sub_self, sub_zero]
  obtain ⟨Ψ,hu,hG,_,hsimple⟩ := realize_projector hh hi hc
  refine ⟨penalty V Finset.univ, Ψ, QuadraticFermion.sum _ (mode_quadratic V), penalty_pos _ _,
    formula hv hc hs hm, hu, hG, ?_, ?_⟩
  · have hn : generalizedRDM (fockDensity Ψ) * V = 0 := by
      unfold V
      rw [hG, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, hi,
        sub_self, Matrix.zero_mul]
    exact (penalty_kernel _ _ _).mpr fun i _ => empty_of_null hn i
  intro y hy
  apply hsimple y
  apply (penalty_kernel _ _ _).mpr
  intro i hi'
  let U : Mat := hh.eigenvectorUnitary
  have hz : hh.eigenvalues i = 0 := (Finset.mem_filter.mp hi').2
  have hn := combine_modes (V := V) (Vᴴ * D⁻¹ * U)
    (fun j => (penalty_kernel _ _ _).mp hy j (Finset.mem_univ _)) i
  have hd' := isUnit_iff_ne_zero.mpr (hd.posSemidef.posDef_iff_det_ne_zero.mp hd)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hv, Matrix.mul_assoc (1-G),
    Matrix.mul_nonsing_inv _ hd', Matrix.mul_one] at hn
  have hk : mode ((1-G)*U) i = mode U i := by
    have hu' (k : I) : ((1-G)*U) k i = U k i := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply]
      have h := eigenbasis hh i k
      rw [hz, Complex.ofReal_zero, zero_mul] at h
      rw [show ∑ j, G k j * U j i = 0 from h, sub_zero]
    simp only [mode, rotatedField, transpose_apply, hu']
  rw [hk] at hn
  exact hn

end

end QM.ManyBody.Nambu
