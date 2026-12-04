/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Damped.Bounds
import QM.ManyBody.Torus.Position.Current
import QM.ManyBody.Torus.Operators

/-!
# Squared gradient in the one-particle nonlinear model

## Main results

* `modelGradSq_bound` controls the H² norm of the nonlinear external term by
  the square of the H³ wavefunction norm in dimension at most three.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

variable {D : ℕ}

/-- The sum of the one-particle densities of the weak spatial derivatives. -/
noncomputable def modelGradSq (ψ : Wf 1 D) : Fn D := ∑ j, density (derivCoeff ψ j)

/-- Comparison of the exact squared energy weights used in the one-particle remark. -/
theorem model_H12_le {ψ : Wf 1 D} (hψ : MemHsN 3 ψ) :
    MemH12 ψ ∧ normH12Sq ψ ≤ 4 * normHsSqN 3 ψ := by
  have hle (p : Fin 1 → Mom D) :
      (1 + kSq (totalMom p) ^ 2) * (1 + kSqN p) * ‖ψ p‖ ^ 2 ≤
        4 * ((1 + kSqN p ^ 3) * ‖ψ p‖ ^ 2) := by
    have hp : totalMom p = p 0 := Fin.sum_univ_one _
    have hk : kSqN p = kSq (p 0) := Fin.sum_univ_one _
    rw [hp, hk, ← mul_assoc (4 : ℝ)]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hn := kSq_nonneg (p 0)
    nlinarith [sq_nonneg (kSq (p 0) - 1), mul_nonneg hn (sq_nonneg (kSq (p 0) - 1))]
  have hs := (hψ.mul_left 4).of_nonneg_of_le (fun p => by
    have := kSqN_nonneg p
    positivity) hle
  exact ⟨hs, (hs.tsum_le_tsum hle (hψ.mul_left 4)).trans_eq tsum_mul_left⟩

/-- The H² norm squared of the squared gradient is bounded by C times the
fourth power of the ordinary H³ norm. The coefficient input is the complete
one-particle H³ space. -/
theorem modelGradSq_bound (hD : D ≤ 3) :
    ∃ C ≥ (0 : ℝ), ∀ ψ : Wf 1 D, MemHsN 3 ψ →
      MemHs 2 (modelGradSq ψ) ∧ normHsSq 2 (modelGradSq ψ) ≤ C * normHsSqN 3 ψ ^ 2 := by
  have hd : (D : ℝ) ≤ 3 := by exact_mod_cast hD
  obtain ⟨K, hK, hb⟩ := rhoBil_bound (N := 1) (D := D) (s := 2) (s₁ := 2) (s₂ := 2)
    (by norm_num) (by norm_num) (by push_cast; linarith)
  refine ⟨64 * K * (D : ℝ)^2, by positivity, fun ψ hψ => ?_⟩
  obtain ⟨h12,h12b⟩ := model_H12_le hψ
  let A j := density (derivCoeff ψ j)
  let E := normHsSqN 3 ψ
  have hE := ne_normHsSqN_nonneg 3 ψ
  have ha (j : Fin D) : MemHs 2 (A j) ∧ normHsSq 2 (A j) ≤ 64 * K * E ^ 2 := by
    have hle (p : Fin 1 → Mom D) : totWeight 2 p * ‖derivCoeff ψ j p‖ ^ 2 ≤
        totWeight 2 p * (√(kSq (p 0)) * ‖ψ p‖) ^ 2 := by
      have he : derivCoeff ψ j p = ((kComp (p 0) j : ℝ) : ℂ) * Complex.I * ψ p := by
        dsimp only [derivCoeff, kComp]; push_cast; ring
      rw [he, norm_mul, norm_mul, Complex.norm_I, mul_one, mul_pow, mul_pow,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (kSq_nonneg _)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (ke_kComp_sq_le _ _) (sq_nonneg _)) (ne_totWeight_nonneg _ _)
    have hs := (summable_totWeight_two_kSq h12).of_nonneg_of_le
      (fun p => mul_nonneg (ne_totWeight_nonneg _ _) (sq_nonneg _)) hle
    have hn : totNormSq 2 (fun p => ‖derivCoeff ψ j p‖) ≤ 8 * E :=
      ((hs.tsum_le_tsum hle (summable_totWeight_two_kSq h12)).trans (du_totNormSq_kSq_le h12)).trans
        (by dsimp [E]; linarith)
    have hn0 : 0 ≤ totNormSq 2 (fun p => ‖derivCoeff ψ j p‖) :=
      tsum_nonneg fun p => mul_nonneg (ne_totWeight_nonneg _ _) (sq_nonneg _)
    obtain ⟨hm, hbound⟩ := hb _ _ hs hs
    refine ⟨hm, hbound.trans ?_⟩
    calc _ ≤ K * (8 * E) * (8 * E) := by gcongr
      _ = _ := by ring
  let w (q : Mom D) := 1 + kSq q ^ 2
  have hle q : w q * ‖modelGradSq ψ q‖ ^ 2 ≤
      (D : ℝ) * (∑ j, w q * ‖A j q‖ ^ 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin D => (1:ℝ))
      (fun j => ‖A j q‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    have h1 : ‖modelGradSq ψ q‖ ≤ ∑ j, ‖A j q‖ := by
      simpa [modelGradSq, A, Finset.sum_apply] using norm_sum_le (Finset.univ) (fun j => A j q)
    rw [← Finset.mul_sum]
    have h2 := (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hcs
    calc _ ≤ w q * ((D : ℝ) * ∑ j, ‖A j q‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by dsimp [w]; positivity)
      _ = _ := by ring
  have hsum := summable_sum (s := Finset.univ) (fun j _ => (ha j).1)
  have hs := (hsum.mul_left (D : ℝ)).of_nonneg_of_le (fun q =>
    mul_nonneg (by dsimp [w]; positivity) (sq_nonneg _)) hle
  refine ⟨hs, (hs.tsum_le_tsum hle (hsum.mul_left (D : ℝ))).trans ?_⟩
  rw [tsum_mul_left, Summable.tsum_finsetSum (fun j _ => (ha j).1)]
  calc _ ≤ (D : ℝ) * ∑ _ : Fin D, (64 * K * E ^ 2) := by gcongr; exact (ha _).2
    _ = _ := by simp [E]; ring

/-- A classical H⁴ state has the H² current divergence appearing in the model
dissipation. No uniform H⁴ bound enters the H³ differential inequality. -/
theorem model_divCurrent_memHs_two (hD : D ≤ 3) {ψ : Wf 1 D} (hψ : MemHsN 4 ψ) :
    MemHs 2 (divCurrent ψ) := by
  have hd : (D : ℝ) ≤ 3 := by exact_mod_cast hD
  obtain ⟨_, _, h⟩ := rhoBil_bound (N := 1) (D := D) (s := 2) (s₁ := 2) (s₂ := 2)
    (by norm_num) (by norm_num) (by push_cast; linarith)
  have hp (p : Fin 1 → Mom D) : totalMom p = p 0 := Fin.sum_univ_one _
  have hk (p : Fin 1 → Mom D) : kSqN p = kSq (p 0) := Fin.sum_univ_one _
  have hw (x : ℝ) (hx : 0 ≤ x) : (1+x)^2 ≤ 4 * (1+x^4) ∧
      (1+x)^2 * x^2 ≤ 4 * (1+x^4) := by
    constructor <;>
      nlinarith [sq_nonneg (x^2-1), sq_nonneg (x-1), mul_nonneg (sq_nonneg (x-1)) (sq_nonneg x)]
  have ha : Summable (fun p => totWeight 2 p * ‖ψ p‖ ^ 2) :=
    (hψ.mul_left 4).of_nonneg_of_le (fun p => mul_nonneg (ne_totWeight_nonneg _ _) (sq_nonneg _))
      (fun p => by
        rw [totWeight, Real.rpow_two, hp, hk, ← mul_assoc (4:ℝ)]
        exact mul_le_mul_of_nonneg_right (hw _ (kSq_nonneg _)).1 (sq_nonneg _))
  have hb : Summable (fun p => totWeight 2 p * ‖lapOne ψ p‖ ^ 2) :=
    (hψ.mul_left 4).of_nonneg_of_le (fun p => mul_nonneg (ne_totWeight_nonneg _ _) (sq_nonneg _))
      (fun p => by
        rw [totWeight, Real.rpow_two, hp, hk, lapOne, norm_mul, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg (kSq_nonneg _), mul_pow, ← mul_assoc, ← mul_assoc (4:ℝ)]
        exact mul_le_mul_of_nonneg_right (hw _ (kSq_nonneg _)).2 (sq_nonneg _))
  have hs := (h _ _ ha hb).1.sub (h _ _ hb ha).1
  exact hs.congr fun q => by simp [divCurrent]

end DFT.Continuum.Torus.TimeDependent.Density
