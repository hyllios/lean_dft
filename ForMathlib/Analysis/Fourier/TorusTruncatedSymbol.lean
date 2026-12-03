/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import ForMathlib.Analysis.Fourier.TorusSobolevBounds

/-!
# The truncated symbol `b_M(P) = min(|P|², M²)`

The truncated kinetic symbol of the regularized energy of Lemma 3.8 of arXiv:2611.22942
(`DFT/Continuum/Torus/TimeDependent/Density/Momentum/Regularity/`), with its elementary bounds. The names
keep the namespace `DFT.Continuum.Torus.TDDFT` until upstreamed.

## Main definitions and results

* `rgB M P`: `min(|P|², M²)`; `rgB_eq_sq`, `rgB_le`, `rgB_le_sq`, `rgB_nonneg`.
* `rg_b_comm`: `|b_M(P) - b_M(P - q)| ≤ 2|q|² + |P - q|²`.
* `rg_current_bound`: the bound on the current term weighted by `1 + b_M²`.
-/

namespace DFT.Continuum.Torus.TDDFT

variable {D N : ℕ}

section

open Complex Filter Set Topology
open scoped ComplexConjugate

/-- `|𝒫|²` as a function of the total momentum. -/
noncomputable def rgP2 (P : Mom D) : ℝ := kSq P

end

section

open Set

/-- The truncated `b_M(P) = |P|²_M = min(|P|², M²)`. -/
noncomputable def rgB (M : ℝ) (P : Mom D) : ℝ := min (kSq P) (M ^ 2)

theorem rgB_nonneg (M : ℝ) (P : Mom D) : 0 ≤ rgB M P :=
  le_min (kSq_nonneg P) (sq_nonneg M)

theorem rgB_le (M : ℝ) (P : Mom D) : rgB M P ≤ kSq P := min_le_left _ _

end

section

open Complex Filter Set Topology
open scoped ComplexConjugate

/-- **The current term** `A₁₁`: `‖∑_q (1 + |q|⁴_M) Ŵ(q) i ∇·j(-q)/N‖ ≤ N⁻¹ ‖W‖_{H²} ‖∇·j‖_{H²}`. -/
theorem rg_current_bound (M : ℝ) {W dv : Fn D} (hW : MemHs 2 W) (hdv : MemHs 2 dv) :
    Summable (fun q => ‖(((1 + rgB M q ^ 2) : ℝ) : ℂ) * W q * (I * dv (-q) / N)‖) ∧
    ‖∑' q, (((1 + rgB M q ^ 2) : ℝ) : ℂ) * W q * (I * dv (-q) / N)‖
      ≤ (1 / N) * (√(normHsSq 2 W) * √(normHsSq 2 dv)) := by
  have hpos : ∀ q : Mom D, 0 ≤ 1 + kSq q ^ 2 := fun q => by have := kSq_nonneg q; positivity
  set fW : Mom D → ℝ := fun q => √(1 + kSq q ^ 2) * ‖W q‖ with hfW
  set gd : Mom D → ℝ := fun q => √(1 + kSq q ^ 2) * ‖dv (-q)‖ with hgd
  have hfW2 : Summable fun q => fW q ^ 2 :=
    hW.congr fun q => by simp only [hfW, mul_pow, Real.sq_sqrt (hpos q)]
  have hgd2' : Summable fun q => (1 + kSq (-q) ^ 2) * ‖dv (-q)‖ ^ 2 :=
    (Equiv.neg (Mom D)).summable_iff.mpr hdv
  have hgd2 : Summable fun q => gd q ^ 2 :=
    hgd2'.congr fun q => by simp only [hgd, mul_pow, Real.sq_sqrt (hpos q), kSq_neg]
  have hgdsum : ∑' q, gd q ^ 2 = normHsSq 2 dv := by
    rw [normHsSq, ← (Equiv.neg (Mom D)).tsum_eq]
    refine tsum_congr fun q => ?_
    simp only [hgd, mul_pow, Real.sq_sqrt (hpos q), Equiv.neg_apply, kSq_neg, neg_neg]
  have hfWsum : ∑' q, fW q ^ 2 = normHsSq 2 W :=
    tsum_congr fun q => by simp only [hfW, mul_pow, Real.sq_sqrt (hpos q)]
  obtain ⟨sfg, hfg⟩ := ForMathlib.summable_mul_and_tsum_mul_sq_le
    (fun q => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (fun q => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hfW2 hgd2
  rw [hfWsum, hgdsum] at hfg
  have hnW0 : 0 ≤ normHsSq 2 W := tsum_nonneg fun m => mul_nonneg (hpos m) (sq_nonneg _)
  have hfg' : ∑' q, fW q * gd q ≤ √(normHsSq 2 W) * √(normHsSq 2 dv) := by
    rw [← Real.sqrt_mul hnW0]
    exact (le_abs_self _).trans (Real.abs_le_sqrt hfg)
  have hterm : ∀ q, ‖(((1 + rgB M q ^ 2) : ℝ) : ℂ) * W q * (I * dv (-q) / N)‖
      ≤ (1 / N) * (fW q * gd q) := by
    intro q
    have hb : 1 + rgB M q ^ 2 ≤ 1 + kSq q ^ 2 := by
      have := pow_le_pow_left₀ (rgB_nonneg M q) (rgB_le M q) 2; linarith
    have e : ‖(((1 + rgB M q ^ 2) : ℝ) : ℂ) * W q * (I * dv (-q) / N)‖
        = (1 / N) * ((1 + rgB M q ^ 2) * (‖W q‖ * ‖dv (-q)‖)) := by
      rw [norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_real, Complex.norm_I,
        Complex.norm_natCast, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      ring
    have e2 : fW q * gd q = (1 + kSq q ^ 2) * (‖W q‖ * ‖dv (-q)‖) := by
      simp only [hfW, hgd]
      have hs := Real.mul_self_sqrt (hpos q)
      calc √(1 + kSq q ^ 2) * ‖W q‖ * (√(1 + kSq q ^ 2) * ‖dv (-q)‖)
          = (√(1 + kSq q ^ 2) * √(1 + kSq q ^ 2)) * (‖W q‖ * ‖dv (-q)‖) := by ring
        _ = _ := by rw [hs]
    rw [e, e2]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (by positivity))
      (by positivity)
  have sm := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (sfg.mul_left ((1 : ℝ) / N))
  refine ⟨sm, (norm_tsum_le_tsum_norm sm).trans ?_⟩
  refine (Summable.tsum_le_tsum hterm sm (sfg.mul_left _)).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hfg' (by positivity)

end

section

open Set

theorem rgB_le_sq (M : ℝ) (P : Mom D) : rgB M P ≤ M ^ 2 := min_le_right _ _

end

section

open Complex Filter Set Topology
open scoped ComplexConjugate

theorem rg_rgB_abs_le (M : ℝ) (P : Mom D) : |rgB M P| ≤ M ^ 2 := by
  rw [abs_of_nonneg (rgB_nonneg M P)]; exact rgB_le_sq M P

end

section

open Set

/-- `b_M(P) = min(|P|, M)²`. -/
theorem rgB_eq_sq {M : ℝ} (hM : 0 ≤ M) (P : Mom D) : rgB M P = min (√(kSq P)) M ^ 2 := by
  have hs := Real.sq_sqrt (kSq_nonneg P)
  rcases le_total (√(kSq P)) M with h | h
  · rw [min_eq_left h, hs, rgB, min_eq_left]
    rw [← hs]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  · rw [min_eq_right h, rgB, min_eq_right]
    rw [← hs]; exact pow_le_pow_left₀ hM h 2

/-- **The commutator symbol**: `|b_M(P) - b_M(P - q)| ≤ 2|q|² + |P - q|²`. -/
theorem rg_b_comm (M : ℝ) (P q : Mom D) :
    |rgB M P - rgB M (P - q)| ≤ 2 * kSq q + kSq (P - q) := by
  have h1 := abs_min_sub_min_le_max (kSq P) (M ^ 2) (kSq (P - q)) (M ^ 2)
  simp only [sub_self, abs_zero] at h1
  refine (h1.trans (max_le le_rfl (abs_nonneg _))).trans ?_
  have h2 : kSq P ≤ 2 * kSq q + 2 * kSq (P - q) := by
    have := kSq_add_le q (P - q)
    rwa [add_sub_cancel] at this
  rw [abs_le]
  constructor <;> linarith [kSq_nonneg P, kSq_nonneg q, kSq_nonneg (P - q)]

end

end DFT.Continuum.Torus.TDDFT
