/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import ForMathlib.Analysis.Fourier.TorusPosition

/-!
# Frequencies on the unit torus

The zero Fourier coefficient is the spatial integral. Every nonzero frequency has squared length at least 4π².
-/

namespace DFT.Continuum.Torus.TDDFT

open MeasureTheory UnitAddTorus ForMathlib

variable {D : ℕ}

/-- The component `kₐ = 2π mₐ` of the momentum `k = 2πm`. -/
noncomputable def kComp (m : Mom D) (a : Fin D) : ℝ := 2 * Real.pi * (m a : ℝ)

/-- `∑ₐ kₐ² = |k|²`. -/
theorem sum_kComp_sq (m : Mom D) : ∑ a, kComp m a ^ 2 = kSq m := by
  simp only [kComp, kSq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem ke_kComp_sq_le (m : Mom D) (a : Fin D) : kComp m a ^ 2 ≤ kSq m := by
  rw [← sum_kComp_sq]
  exact Finset.single_le_sum (f := fun b => kComp m b ^ 2) (fun b _ => sq_nonneg _)
    (Finset.mem_univ a)

/-- `|kₐ| ≤ 1 + |k|²`. -/
theorem ke_abs_kComp_le (m : Mom D) (a : Fin D) : |kComp m a| ≤ 1 + kSq m := by
  have h : kComp m a ^ 2 ≤ kSq m := by
    rw [← sum_kComp_sq]
    exact Finset.single_le_sum (f := fun b => kComp m b ^ 2) (fun b _ => sq_nonneg _)
      (Finset.mem_univ a)
  nlinarith [abs_nonneg (kComp m a), sq_abs (kComp m a)]

/-- `|k|² > 0` for `k ≠ 0`. -/
theorem kSq_pos_of_ne_zero {m : Mom D} (hm : m ≠ 0) : 0 < kSq m := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hm
  have h1 := sq_le_kSq m a
  have h2 : ((m a : ℤ) : ℝ) ≠ 0 := by exact_mod_cast ha
  have h3 : 0 < ((m a : ℤ) : ℝ) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 h2).symm
  linarith

/-- `4π² ≤ |k|²` for `k ≠ 0`. -/
theorem ke_four_pi_sq_le_kSq {m : Mom D} (hm : m ≠ 0) : 4 * Real.pi ^ 2 ≤ kSq m := by
  obtain ⟨a, ha⟩ : ∃ a, m a ≠ 0 := by
    by_contra h
    push Not at h
    exact hm (funext h)
  have h1 : (1 : ℝ) ≤ ((m a : ℤ) : ℝ) ^ 2 := by
    have h := Int.one_le_abs ha
    have h' : (1 : ℝ) ≤ |((m a : ℤ) : ℝ)| := by exact_mod_cast h
    nlinarith [sq_abs ((m a : ℤ) : ℝ), abs_nonneg ((m a : ℤ) : ℝ)]
  have h2 : ((m a : ℤ) : ℝ) ^ 2 ≤ ∑ b, ((m b : ℤ) : ℝ) ^ 2 :=
    Finset.single_le_sum (f := fun b => ((m b : ℤ) : ℝ) ^ 2) (fun b _ => sq_nonneg _)
      (Finset.mem_univ a)
  unfold kSq
  nlinarith [Real.pi_pos]

/-- `f̂(0) = ∫_Λ f`. -/
theorem mFourierCoeff_zero_eq_integral (f : TorusL2 (Fin D)) :
    mFourierCoeff f 0 = ∫ x, f x ∂torusMeasure (Fin D) := by
  simp only [mFourierCoeff, neg_zero, mFourier_zero, ContinuousMap.one_apply, one_smul]
  rfl

end DFT.Continuum.Torus.TDDFT
