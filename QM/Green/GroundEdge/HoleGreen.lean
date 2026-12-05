/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.GroundEdge.HoleTransform
import QM.Green.Explicit

/-!
# Lehmann representation in hole coordinates

## Main results

* `HoleTransform.green_transform` reflects the poles and exchanges addition and removal weights.
-/

namespace QM.Green.HoleTransform
open Matrix Complex QM.ManyBody
variable {M : ℕ} {H : FockOp M}

lemma green_transform (hH : H.IsHermitian) {ψ : Fock M} {e : ℝ}
    (he : toFockCLM H ψ = (e : ℂ) • ψ) {z : ℂ} (hz : 0 < z.im) (i j : Fin M) :
    greenMat (transform H) (U ψ) z i j = -star (greenMat H ψ (-star z) i j) := by
  let v := hH.eigenvectorBasis
  let E := hH.eigenvalues
  let α (i : Fin M) k := inner ℂ (v k) (creOp i ψ)
  let β (i : Fin M) k := inner ℂ (v k) (annOp i ψ)
  have heig (k) : toFockCLM H (v k) = (E k : ℂ) • v k := toFockCLM_eigenvectorBasis hH k
  have hp i : creOp i ψ = ∑ k, α i k • v k := (v.sum_repr' _).symm
  have hm i : annOp i ψ = ∑ k, β i k • v k := (v.sum_repr' _).symm
  have eo : Orthonormal ℂ (fun k => U (v k)) := by
    rw [orthonormal_iff_ite]
    intro k l
    rw [inner_U]
    exact orthonormal_iff_ite.mp v.orthonormal k l
  have ueig (k) : toFockCLM (transform H) (U (v k)) = (E k : ℂ) • U (v k) := by
    rw [intertwine, heig, map_smul]
  have ue : toFockCLM (transform H) (U ψ) = (e : ℂ) • U ψ := by rw [intertwine, he, map_smul]
  have up i : creOp i (U ψ) = ∑ k, β i k • U (v k) := by
    rw [← U_ann, hm, map_sum]; simp only [map_smul]
  have um i : annOp i (U ψ) = ∑ k, α i k • U (v k) := by
    rw [← U_cre, hp, map_sum]; simp only [map_smul]
  rw [greenMat_of_decomp (transform_hermitian hH) ue eo ueig up eo ueig um hz,
    greenMat_of_decomp hH he v.orthonormal heig hp v.orthonormal heig hm
      (z := -star z) (by simpa using hz)]
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply,
    star_add, star_sum, star_mul', star_inv₀, star_sub, star_neg, Complex.star_def,
    Complex.conj_conj, conj_ofReal, neg_add_rev, ← Finset.sum_neg_distrib]
  have flip (x y : ℝ) : -z - ((x - y : ℝ) : ℂ) = -(z - ((y - x : ℝ) : ℂ)) := by
    push_cast; ring
  simp only [flip, inv_neg, neg_mul, neg_neg]

lemma greenEns_transform {n : ℕ} (hH : H.IsHermitian) {ψ : Fin n → Fock M} {e : ℝ}
    (he : ∀ k, toFockCLM H (ψ k) = (e : ℂ) • ψ k) (w : Fin n → ℝ)
    {z : ℂ} (hz : 0 < z.im) (i j : Fin M) :
    greenEns (transform H) w (fun k => U (ψ k)) z i j =
      -star (greenEns H w ψ (-star z) i j) := by
  simp only [greenEns, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    green_transform hH (he _) hz, star_sum, star_mul', Complex.star_def, conj_ofReal,
    Finset.sum_neg_distrib, mul_neg]

end QM.Green.HoleTransform
