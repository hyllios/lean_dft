/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Ensemble.Reference

/-!
# A density-compensating rotation at the interacting benchmark

Use unnormalized eigenvectors to keep all density and energy changes
rational in the rotation parameter. The third singlet is unchanged.

## Main results

* `Dimer.rotated_density` computes the first-order change in the density.
* `Dimer.rotated_energy` exhibits the second-order variational cost.
-/

namespace DFT.Lattice.Bridge.Ensemble
namespace Dimer

noncomputable section
open Matrix QM.Finite QM.Finite.Ensemble DFT.Lattice.Bridge.HubbardDimer.Response

def central (p q : ℝ) := (3 + 4*p - 13*q) / 14
def spread (p q : ℝ) := 1 - 2*p - q
def slope (p q : ℝ) := -1 + 2*p + 7/2*q

private def rows (t : ℝ) : Mat :=
  !![2+2*t, 3-t, 1-t; 14-6*t, -7-9*t, -7-3*t; 1, -2, 4]

private def sqNorm (t : ℝ) : Fin 3 → ℝ :=
  ![14+6*t^2, 294+126*t^2, 21]

private def vector (t : ℝ) (i : Fin 3) : EuclideanSpace ℂ (Fin 3) :=
  (↑(√(sqNorm t i)) : ℂ)⁻¹ • WithLp.toLp 2 (rows t i)

private lemma sqNorm_pos (t : ℝ) (i : Fin 3) : 0 < sqNorm t i := by
  fin_cases i <;> norm_num [sqNorm] <;> positivity

private lemma ortho (t : ℝ) : Orthonormal ℂ (vector t) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  have he : inner ℂ (WithLp.toLp 2 (rows t i) : EuclideanSpace ℂ (Fin 3))
      (WithLp.toLp 2 (rows t j)) = if i = j then (sqNorm t i : ℂ) else 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    fin_cases i <;> fin_cases j <;>
      norm_num [rows, sqNorm, dotProduct, Fin.sum_univ_three, map_ofNat] <;> ring
  rw [vector, vector, inner_smul_left, inner_smul_right, he]
  split
  · subst j
    have h := sqNorm_pos t i
    have hs : (↑(√(sqNorm t i)) : ℂ)^2 = ↑(sqNorm t i) := by
      exact_mod_cast Real.sq_sqrt h.le
    have hn : (↑(√(sqNorm t i)) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr h).ne'
    simp only [map_inv₀, Complex.conj_ofReal]
    field_simp
    exact hs.symm
  · simp

def rotated (t : ℝ) : Frame :=
  OrthonormalBasis.mk (ortho t)
    ((ortho t).linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge

private lemma pure (t : ℝ) (i : Fin 3) (H : Mat) :
    (proj (rotated t i) * H).trace =
      (star (rows t i) ⬝ᵥ H *ᵥ rows t i) / (sqNorm t i : ℂ) := by
  have hi : rotated t i = vector t i := by simp [rotated]
  rw [hi, proj, trace_mul_comm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm, vector,
    WithLp.ofLp_smul, WithLp.ofLp_toLp, star_smul, mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul]
  change ((starRingEnd ℂ) _ * _) = _
  rw [map_inv₀, Complex.conj_ofReal, ← mul_assoc, ← mul_inv, ← sq, ← Complex.ofReal_pow,
    Real.sq_sqrt (sqNorm_pos t i).le, div_eq_inv_mul]

private lemma evaluate (t p q : ℝ) (h : Allowed p q) (H : Mat)
    (r : Fin 3 → ℝ) (he : ∀ i, star (rows t i) ⬝ᵥ H *ᵥ rows t i = (r i : ℂ)) :
    energy H (weights h) (rotated t) = ∑ i, (weights h).w i * (r i / sqNorm t i) := by
  rw [energy, state, Matrix.sum_mul, trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_mul_assoc, trace_smul, smul_eq_mul, pure, he,
    ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re]

variable {p q : ℝ}

theorem rotated_density (h : Allowed p q) (t : ℝ) :
    energy bias (weights h) (rotated t) =
      central p q + spread p q * ((35*t + 6*t^2) / (49+21*t^2)) := by
  rw [evaluate t p q h bias ![3+10*t+3*t^2,147-210*t+27*t^2,-15]]
  · norm_num [weights, Fin.sum_univ_three, sqNorm, central, spread]
    field_simp
    ring
  · intro i
    fin_cases i <;> norm_num [bias, rows, mulVec, dotProduct, Fin.sum_univ_three, map_ofNat] <;>
      ring

theorem rotated_energy (h : Allowed p q) (t : ℝ) :
    energy singletH (weights h) (rotated t) =
      slope p q + spread p q * (6*t^2 / (7+3*t^2)) := by
  rw [evaluate t p q h singletH ![-14+6*t^2,294-126*t^2,105/2]]
  · norm_num [weights, Fin.sum_univ_three, sqNorm, slope, spread]
    field_simp
    ring
  · intro i
    fin_cases i <;> norm_num [singletH, rows, mulVec, dotProduct, Fin.sum_univ_three,
      map_ofNat] <;> ring

end
end Dimer

end DFT.Lattice.Bridge.Ensemble
