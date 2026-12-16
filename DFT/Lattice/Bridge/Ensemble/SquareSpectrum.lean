/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Spectroscopy.Square
import DFT.Scope.WeightedHK

/-!
# Complete square spectrum on the family of hidden potentials

The two field-dependent levels are split off from a doublet at 5/2.
An explicit basis keeps the ordering transparent up to the crossings.

## Main results

* `SquareGOK.eigen` diagonalizes the shifted six-state Hamiltonian.
* `SquareGOK.minimum` evaluates its fixed-weight variational problem.
-/

namespace DFT.Lattice.Bridge.Ensemble
namespace SquareGOK

noncomputable section
open Matrix QM.Finite QM.Finite.Ensemble DFT.Lattice.Bridge.Square.Spectroscopy

def radius (a : ℝ) := √(1 + a^2)

theorem radius_pos (a : ℝ) : 0 < radius a := by unfold radius; positivity
theorem radius_sq (a : ℝ) : radius a ^ 2 = 1 + a^2 := Real.sq_sqrt (by positivity)

def levels (a : ℝ) : Fin 6 → ℝ :=
  ![0, 5/2 - 2*radius a, 5/2, 5/2, 5/2 + 2*radius a, 5]

private def modes (a : ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
  let r : ℂ := radius a
  !![0, 2, 1, 4, 2, 0;
     r-a, 1, 0, 0, -1, -r-a;
     1, a, 0, 0, -a, 1;
     0, 3, 4, -4, 3, 0;
     r+a, -1, 0, 0, 1, -r+a;
     0, 2, -4, -1, 2, 0]

private def sqNorm (a : ℝ) : Fin 6 → ℝ :=
  ![25, 4 * radius a ^ 2, 2 * radius a ^ 2, 50, 4 * radius a ^ 2, 25]

private lemma radical (a : ℝ) : (radius a : ℂ)^2 = 1 + (a : ℂ)^2 := by
  exact_mod_cast radius_sq a

-- Split the finite Gram matrix into scalar products before reducing the radical.
set_option maxHeartbeats 1600000 in
-- Normalize each of the 36 inner products separately.
private lemma gram (a : ℝ) (i j : Fin 6) :
    inner ℂ (WithLp.toLp 2 (modes a i) : EuclideanSpace ℂ (Fin 6))
      (WithLp.toLp 2 (modes a j)) = if i = j then (sqNorm a i : ℂ) else 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  fin_cases i <;> fin_cases j <;>
    norm_num [modes, sqNorm, dotProduct, Fin.sum_univ_succ, map_ofNat] <;>
    ring_nf <;> rw [radical] <;> ring

private def vector (a : ℝ) (i : Fin 6) : EuclideanSpace ℂ (Fin 6) :=
  (↑(√(sqNorm a i)) : ℂ)⁻¹ • WithLp.toLp 2 (modes a i)

private lemma ortho (a : ℝ) : Orthonormal ℂ (vector a) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  rw [vector, vector, inner_smul_left, inner_smul_right, gram]
  split
  · subst j
    have hr := radius_pos a
    have h : 0 < sqNorm a i := by fin_cases i <;> norm_num [sqNorm] <;> positivity
    have hs : (↑(√(sqNorm a i)) : ℂ)^2 = ↑(sqNorm a i) := by
      exact_mod_cast Real.sq_sqrt h.le
    have hn : (↑(√(sqNorm a i)) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr h).ne'
    simp only [map_inv₀, Complex.conj_ofReal]
    field_simp
    exact hs.symm
  · simp

abbrev Frame := OrthonormalBasis (Fin 6) ℂ (EuclideanSpace ℂ (Fin 6))

def basis (a : ℝ) : Frame :=
  OrthonormalBasis.mk (ortho a)
    ((ortho a).linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge

-- The six sparse rows give 36 small scalar eigenvalue equations.
set_option maxHeartbeats 1200000 in
-- Each coordinate uses a different row of the six-state matrix.
theorem eigen (a : ℝ) (i : Fin 6) :
    shifted a *ᵥ (basis a i).ofLp = (levels a i : ℂ) • (basis a i).ofLp := by
  have he : shifted a *ᵥ modes a i = (levels a i : ℂ) • modes a i := by
    rw [rows]
    ext j
    fin_cases i <;> fin_cases j <;>
      norm_num [modes, levels] <;> ring_nf <;> rw [radical] <;> ring
  have hi : basis a i = vector a i := by simp [basis]
  rw [hi, vector, WithLp.ofLp_smul, WithLp.ofLp_toLp, mulVec_smul, he, smul_comm]

lemma ordered {a : ℝ} (ha : |a| < 3 / 4) : Monotone (levels a) := by
  have hr := radius_pos a
  have h : radius a < 5/4 := by
    obtain ⟨hl,hu⟩ := abs_lt.mp ha
    nlinarith [radius_sq a]
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  fin_cases i <;> norm_num [levels, Fin.succ, Fin.castSucc] <;> linarith

def value (w : Weights 6) (a : ℝ) :=
  (5/2) * (w.w 1 + w.w 2 + w.w 3 + w.w 4) + 5*w.w 5 -
    2 * (w.w 1 - w.w 4) * radius a

theorem minimum {a : ℝ} (ha : |a| < 3 / 4) (w : Weights 6) :
    IsLeast (Set.range (energy (shifted a) w)) (value w a) := by
  have h : value w a = ∑ i, w.w i * levels a i := by
    simp [value, levels, Fin.sum_univ_succ]
    ring
  rw [h]
  exact QM.Finite.Ensemble.minimum (hermitian a) (ordered ha) (eigen a) w

end
end SquareGOK

end DFT.Lattice.Bridge.Ensemble
