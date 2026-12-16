/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.Nonlinear.Occupation
import DFT.Continuum.Torus.Bose.Nonlinear.Comparison

/-!
# Comparison with an attractive Fourier potential

## Main results

* `heat_major` bounds all orders of the heat kernel by the heat kernel
  for the potential with Fourier coefficients −|V(q)|.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose.Box

open ForMathlib QM.ManyBody.BoseMode Filter Topology Real

variable {D : ℕ} {β c g : ℝ}

open Matrix
open scoped Matrix.Norms.L2Operator

variable {S : Finset (Mom D)} {V : Fn D}

/-- Linear coupling in the complex continuation of the finite occupation matrix. -/
def along (V : Fn D) (z : ℂ) : Fn D := fun p ↦ z * V p

/-- Auxiliary potential whose negative has nonnegative Fourier coefficients. -/
def attractive (V : Fn D) : Fn D := fun p ↦ -(‖V p‖ : ℂ)

lemma attractive_real (hr : IsReal V) : IsReal (attractive V) := by
  intro p
  simp [attractive, hr p]

lemma attractive_small (hs : Small c g V) : Small c g (attractive V) := by
  simpa [Small, MemL2, normL2Sq, attractive] using hs

lemma along_real (hr : IsReal V) (t : ℝ) : IsReal (along V t) := by
  intro p
  simp [along, hr p]

lemma along_small (hs : Small c g V) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    Small c g (along V t) := by
  have he (p : Mom D) : ‖along V t p‖ ^ 2 = t ^ 2 * ‖V p‖ ^ 2 := by
    simp [along, mul_pow, Real.norm_eq_abs]
  refine ⟨by simpa only [MemL2, he] using (hs.1.mul_left (t ^ 2)), ?_⟩
  have he' : normL2Sq (along V t) = t ^ 2 * normL2Sq V := by
    simp only [normL2Sq, he, tsum_mul_left]
  rw [he', mul_assoc]
  exact (mul_le_of_le_one_left (mul_nonneg (nx_normL2Sq_nonneg _)
    (tsum_nonneg fun _ ↦ by positivity)) (pow_le_one₀ ht hu)).trans hs.2

lemma shift_exp (A : Matrix S S ℂ) (x : ℝ) :
    NormedSpace.exp A = (Real.exp (-x) : ℂ) • NormedSpace.exp (A + (x : ℂ) • 1) := by
  have he : NormedSpace.exp ((x : ℂ) • (1 : Matrix S S ℂ)) =
      (Real.exp x : ℂ) • (1 : Matrix S S ℂ) := by
    rw [← diagonal_one, ← diagonal_smul, ← diagonal_smul, Matrix.exp_diagonal]
    congr 1
    funext j
    simp [← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  rw [Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _), he,
    Matrix.mul_smul, Matrix.mul_one, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_smul]

lemma shift_entry (c g t x : ℝ) (W : Fn D) (i j : S) :
    ((((-t : ℝ) : ℂ) • operator c g S W + (x : ℂ) • (1 : Matrix S S ℂ)) i j) =
      (↑(if i = j then x - t * energy c g i.val else (0 : ℝ)) : ℂ) +
        ((-t : ℝ) : ℂ) * W (i.val - j.val) := by
  by_cases e : i = j <;> simp [operator, localMatrix, e]
  ring

/-- After a scalar shift the free diagonal has nonnegative entries. -/
lemma shifted_major (c g : ℝ) (V : Fn D) {t x : ℝ} (ht : 0 ≤ t)
    (hx : ∀ i : S, t * energy c g i.val ≤ x) (i j : S) :
    let A := fun W ↦ ((-t : ℝ) : ℂ) • operator c g S W + (x : ℂ) • (1 : Matrix S S ℂ)
    Major (fun z ↦ A (along V z) i j) (A (attractive V) i j) := by
  intro A
  simp only [A, shift_entry]
  refine (Major.const (ite_nonneg (sub_nonneg.mpr (hx i)) le_rfl)).add ?_
  have h := Major.mono (((-t : ℝ) : ℂ) * V (i.val - j.val)) 1
  simpa only [along, attractive, pow_one, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg ht, Complex.ofReal_neg, Complex.ofReal_mul,
    mul_neg, neg_neg, neg_mul, mul_assoc, mul_comm (V _)] using h

/-- The diagonal shift can depend on the cutoff. It cancels out before summation. -/
theorem heat_major (c g : ℝ) (V : Fn D) {t : ℝ} (ht : 0 ≤ t) (p r : S) :
    Major (fun z ↦ NormedSpace.exp (((-t : ℝ) : ℂ) • operator c g S (along V z)) p r)
      (NormedSpace.exp (((-t : ℝ) : ℂ) • operator c g S (attractive V)) p r) := by
  obtain ⟨x,hx⟩ := (Set.finite_range (fun i : S ↦ t * energy c g i.val)).bddAbove
  let A := fun W ↦ ((-t : ℝ) : ℂ) • operator c g S W + (x : ℂ) • (1 : Matrix S S ℂ)
  have he (W : Fn D) : NormedSpace.exp (((-t : ℝ) : ℂ) • operator c g S W) p r =
      (Real.exp (-x) : ℂ) * NormedSpace.exp (A W) p r := by
    rw [shift_exp _ x]
    rfl
  simp_rw [he]
  refine (Major.const (Real.exp_pos _).le).mul (major_exp (A := fun z ↦ A (along V z))
    (B := A (attractive V)) ?_ p r)
  exact shifted_major c g V ht (fun i ↦ hx (Set.mem_range_self i))

end DFT.Continuum.Torus.Bose.Box
