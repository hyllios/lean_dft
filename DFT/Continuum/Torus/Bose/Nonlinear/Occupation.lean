/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.Nonlinear.Spectrum
import DFT.Continuum.Torus.Bose.BoxCutoff

/-!
# Matrix elements of the full thermal occupation

## Main results

* `occupation_formula` identifies the nonlinear matrix inverse in the eigenbasis.
* `occupation_bound` bounds all matrix elements by positive mode populations.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose.Box

open ForMathlib QM.ManyBody.BoseMode Filter Topology Real

variable {D : ℕ} {β c g : ℝ}

open Matrix
open scoped Matrix.Norms.L2Operator

variable {S : Finset (Mom D)} {V : Fn D}

/-- Full projected thermal occupations, with the perturbation at unit coupling. -/
def population (β c g : ℝ) (S : Finset (Mom D)) (V : Fn D) :=
  occupation β (fun p : S ↦ energy c g p.val) (localMatrix S V) 1

lemma population_eq (β c g : ℝ) (S : Finset (Mom D)) (V : Fn D) :
    population β c g S V =
      Ring.inverse (NormedSpace.exp ((β : ℂ) • operator c g S V) - 1) := by
  simp only [population, occupation, one_smul, operator]

lemma exp_spectral {H : Matrix S S ℂ} (h : H.IsHermitian) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • H) = Unitary.conjStarAlgAut ℂ _ h.eigenvectorUnitary
      (diagonal fun j ↦ (Real.exp (t * h.eigenvalues j) : ℂ)) := by
  let L := Unitary.conjStarAlgAut ℂ _ h.eigenvectorUnitary
  have he : H = L (diagonal (fun j ↦ (h.eigenvalues j : ℂ))) := h.spectral_theorem
  let U := h.eigenvectorUnitary
  have hi : U.val⁻¹ = star U.val := Matrix.inv_eq_right_inv (mem_unitaryGroup_iff.mp U.2)
  have hu : IsUnit U.val := ⟨⟨U.val, star U.val, mem_unitaryGroup_iff.mp U.2,
    mem_unitaryGroup_iff'.mp U.2⟩, rfl⟩
  have hL (A : Matrix S S ℂ) : NormedSpace.exp (L A) = L (NormedSpace.exp A) := by
    simpa only [L, Unitary.conjStarAlgAut_apply, hi] using Matrix.exp_conj U.val A hu
  conv_lhs => rw [he, ← map_smul, hL, ← diagonal_smul, Matrix.exp_diagonal]
  apply congrArg L
  congr 1
  funext k
  simp [← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]

lemma invert {A B : Matrix S S ℂ} (h : A * B = 1) : Ring.inverse A = B := by
  let u : (Matrix S S ℂ)ˣ := ⟨A, B, h, mul_eq_one_comm.mp h⟩
  exact Ring.inverse_unit u

theorem occupation_formula (hb : 0 < β) (h : (operator c g S V).IsHermitian)
    (hp : ∀ j, 0 < h.eigenvalues j) (p r : S) :
    population β c g S V p r =
      ∑ j : S, h.eigenvectorUnitary.val p j * (depletion β (h.eigenvalues j) : ℂ) *
        star (h.eigenvectorUnitary.val r j) := by
  let L := Unitary.conjStarAlgAut ℂ _ h.eigenvectorUnitary
  have he : population β c g S V = L (diagonal fun j ↦ (depletion β (h.eigenvalues j) : ℂ)) := by
    rw [population_eq, exp_spectral h]
    apply invert
    rw [← map_one L, ← map_sub, ← map_mul, ← diagonal_one, diagonal_sub,
      diagonal_mul_diagonal]
    congr 2
    funext j
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul, depletion,
      mul_inv_cancel₀ (depletion_den_pos hb (hp j)).ne']
  rw [he, Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
  simp only [mul_diagonal, star_eq_conjTranspose, conjTranspose_apply]

/-- Diagonal populations in the momentum basis. -/
def mass (β : ℝ) (h : (operator c g S V).IsHermitian) (p : S) :=
  ∑ j : S, depletion β (h.eigenvalues j) * ‖h.eigenvectorUnitary.val p j‖ ^ 2

lemma mass_nonneg (hb : 0 < β) (h : (operator c g S V).IsHermitian)
    (hp : ∀ j, 0 < h.eigenvalues j) (p : S) : 0 ≤ mass β h p :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (occupation_pos hb (hp j)).le (sq_nonneg _)

lemma occupation_bound (hb : 0 < β) (h : (operator c g S V).IsHermitian)
    (hp : ∀ j, 0 < h.eigenvalues j) (p r : S) :
    ‖population β c g S V p r‖ ^ 2 ≤ mass β h p * mass β h r := by
  let U := h.eigenvectorUnitary
  let b := fun j ↦ depletion β (h.eigenvalues j)
  let a := fun p j ↦ √(b j) * ‖U.val p j‖
  have e (i j : S) : (a i j) ^ 2 = b j * ‖U.val i j‖ ^ 2 := by
    unfold a
    rw [mul_pow, Real.sq_sqrt (occupation_pos hb (hp j)).le]
  have k (j : S) : ‖U.val p j * (b j : ℂ) * star (U.val r j)‖ = a p j * a r j := by
    have := (occupation_pos hb (hp j)).le
    rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg this]
    unfold a
    rw [mul_mul_mul_comm, Real.mul_self_sqrt this]
    ring
  rw [occupation_formula hb h hp]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (a p) (a r)
  simp_rw [e] at hcs
  change (∑ j, ‖U.val p j * (b j : ℂ) * star (U.val r j)‖) ^ 2 ≤ _
  simp_rw [k]
  exact hcs

lemma mass_bound (hD : D ≤ 3) (hb : 0 < β) (hc : 0 < c) (hg : 0 < g)
    (hs : Small c g V) (h : (operator c g S V).IsHermitian) :
    ∑ p : S, w p.val ^ 2 * mass β h p ≤ traceFactor β c g * embed D := by
  unfold mass
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine le_trans (le_of_eq ?_) (thermal_graph hD hb hc hg hs h)
  simp only [graph, Finset.mul_sum, mul_pow, mul_left_comm]

end DFT.Continuum.Torus.Bose.Box
