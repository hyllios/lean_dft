/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.Wick.Orbitals

/-!
# One-particle matrices for the thermal contractions

## Main results

* `contraction_ann_cre` and `contraction_cre_ann` identify the spectral kernel with the free
  imaginary-time propagator times the vacancy or occupation matrix, respectively.
-/

namespace QM.Green.Wick

open Matrix QM.Finite

variable {M : ℕ} {h : Matrix (Fin M) (Fin M) ℂ}

private noncomputable def spectral (hh : h.IsHermitian) (g : ℝ → ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  let U : Matrix (Fin M) (Fin M) ℂ := hh.eigenvectorUnitary
  U * diagonal (fun k => g (hh.eigenvalues k)) * star U

private lemma spectral_apply (hh : h.IsHermitian) (g : ℝ → ℂ) (i j : Fin M) :
    spectral hh g i j = ∑ k, hh.eigenvectorBasis k i * star (hh.eigenvectorBasis k j) *
      g (hh.eigenvalues k) := by
  rw [spectral, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Matrix.mul_diagonal, star_apply, mul_right_comm]

private lemma spectral_one (hh : h.IsHermitian) : spectral hh (fun _ => 1) = 1 := by
  simp [spectral]

private lemma spectral_add (hh : h.IsHermitian) (f g : ℝ → ℂ) :
    spectral hh f + spectral hh g = spectral hh (fun x => f x + g x) := by
  simp only [spectral, ← add_mul, ← mul_add, diagonal_add]

private lemma spectral_sub (hh : h.IsHermitian) (f g : ℝ → ℂ) :
    spectral hh f - spectral hh g = spectral hh (fun x => f x - g x) := by
  simp only [spectral, ← sub_mul, ← mul_sub, diagonal_sub]

private lemma spectral_mul (hh : h.IsHermitian) (f g : ℝ → ℂ) :
    spectral hh f * spectral hh g = spectral hh (fun x => f x * g x) := by
  let U : Matrix (Fin M) (Fin M) ℂ := hh.eigenvectorUnitary
  have hu : star U * U = 1 := Unitary.coe_star_mul_self _
  unfold spectral
  change U * _ * star U * (U * _ * star U) = U * _ * star U
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (star U) U, hu, Matrix.one_mul,
    ← Matrix.mul_assoc (diagonal _) (diagonal _), diagonal_mul_diagonal]

private lemma exp_spectral (hh : h.IsHermitian) (s : ℝ) :
    NormedSpace.exp ((s : ℂ) • h) = spectral hh (fun x => (Real.exp (s * x) : ℂ)) := by
  rw [hh.exp_smul_eq_sum hh.eigenvectorBasis (E := hh.eigenvalues) (mulVec_eigenvectorBasis' hh)]
  ext i j
  rw [spectral_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  change NormedSpace.exp ((s : ℂ) * hh.eigenvalues k) *
    (hh.eigenvectorBasis k i * star (hh.eigenvectorBasis k j)) = _
  rw [← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp, Complex.ofReal_mul, mul_comm]

/-- Fermi--Dirac occupation matrix in the original site basis. -/
noncomputable def occupation (h : Matrix (Fin M) (Fin M) ℂ) (β : ℝ) :=
  (1 + NormedSpace.exp ((β : ℂ) • h))⁻¹

private lemma occupation_spectral (hh : h.IsHermitian) (β : ℝ) :
    occupation h β = spectral hh (fun x => ((1 + Real.exp (β * x) : ℝ)⁻¹ : ℝ)) := by
  apply Matrix.inv_eq_right_inv
  rw [exp_spectral hh, ← spectral_one hh, spectral_add, spectral_mul]
  trans spectral hh (fun _ => 1)
  · apply congrArg (spectral hh)
    funext x
    norm_cast
    exact mul_inv_cancel₀ (by positivity)
  · rfl

theorem contraction_cre_ann (hh : h.IsHermitian) (β : ℝ) (i j : Fin M) (s t : ℝ) :
    contraction hh β true false i j s t =
      (NormedSpace.exp (((s - t : ℝ) : ℂ) • h) * occupation h β) j i := by
  rw [exp_spectral hh, occupation_spectral hh, spectral_mul, spectral_apply]
  rw [contraction, ite_eq_right (by decide : true ≠ false)]
  simp only [amplitude, energy, ite_false, ite_true,
    Bool.false_eq_true, thermalWeight]
  refine Finset.sum_congr rfl fun k _ => ?_
  change (star (hh.eigenvectorBasis k i) * _ * _) * (hh.eigenvectorBasis k j * _) = _
  rw [sub_mul, Real.exp_sub, mul_neg, Real.exp_neg]
  push_cast
  simp only [div_eq_mul_inv]
  ring

theorem contraction_ann_cre (hh : h.IsHermitian) (β : ℝ) (i j : Fin M) (s t : ℝ) :
    contraction hh β false true i j s t =
      (NormedSpace.exp (((-(s - t) : ℝ) : ℂ) • h) * (1 - occupation h β)) i j := by
  rw [exp_spectral hh, occupation_spectral hh, ← spectral_one hh, spectral_sub, spectral_mul,
    spectral_apply]
  rw [contraction, ite_eq_right (by decide : false ≠ true)]
  simp only [amplitude, energy, ite_false, ite_true,
    Bool.false_eq_true, thermalWeight]
  refine Finset.sum_congr rfl fun k _ => ?_
  change (hh.eigenvectorBasis k i * _ * _) * (star (hh.eigenvectorBasis k j) * _) = _
  have hw (x : ℝ) : (1 + Real.exp (β * -x))⁻¹ = 1 - (1 + Real.exp (β * x))⁻¹ := by
    rw [mul_neg, Real.exp_neg]
    have he := Real.exp_pos (β * x)
    field_simp
    ring
  rw [hw, neg_mul, Real.exp_neg, sub_mul, Real.exp_sub, mul_neg, Real.exp_neg]
  push_cast
  simp only [div_eq_mul_inv, _root_.mul_inv_rev, inv_inv]
  ring

end QM.Green.Wick
