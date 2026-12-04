/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Damped.Sobolev
import ForMathlib.Analysis.ODE.LionsMagenesBound

/-!
# The two duality pairings in the damped density energy

## Main results

* `damped_lions_magenes_energy` gives the H² and L² energy identities separately
  for the density mismatch and its first derivative. (statement pending approval)
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Filter Set MeasureTheory
open scoped ComplexConjugate

variable {D : ℕ}

/-- The Lions–Magenes increments in Lemma 3.10, before substituting the force-balance
equation. The velocity and acceleration are paired on the H¹/H⁻¹ scale. -/
theorem damped_lions_magenes_energy {T Ah Ag Af : ℝ} (hT : 0 ≤ T)
    (h g F : ℝ → Fn D)
    (hh : ∀ t ∈ Icc 0 T, MemHs 3 (h t) ∧ normHsSq 3 (h t) ≤ Ah)
    (hg : ∀ t ∈ Icc 0 T, MemHs 1 (g t) ∧ normHsSq 1 (g t) ≤ Ag)
    (hf : ∀ t ∈ Icc 0 T, MemHsB (-1) (F t) ∧ normHsBSq (-1) (F t) ≤ Af)
    (hd : ∀ q, ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => h s q) (g t q) (Icc 0 T) t)
    (hd' : ∀ q, ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => g s q) (F t q) (Icc 0 T) t) :
    let a := fun t q => (1 + kSq q ^ 2) * (2 * (conj (h t q) * g t q).re)
    let b := fun t q => 2 * (conj (g t q) * F t q).re
    (∀ t ∈ Icc 0 T, Summable (a t) ∧ Summable (b t)) ∧
      IntervalIntegrable (fun t => ∑' q, a t q) volume 0 T ∧
      IntervalIntegrable (fun t => ∑' q, b t q) volume 0 T ∧
      ∀ t ∈ Icc 0 T,
        normHsSq 2 (h t) - normHsSq 2 (h 0) = (∫ s in (0 : ℝ)..t, ∑' q, a s q) ∧
          normL2Sq (g t) - normL2Sq (g 0) = ∫ s in (0 : ℝ)..t, ∑' q, b s q
  := by
  let w (q : Mom D) := 1 + kSq q
  let c (q : Mom D) := √(1 + kSq q ^ 2)
  let lift (u : ℝ → Fn D) (t : ℝ) (q : Mom D) := (c q : ℂ) * u t q
  have hc q : c q ^ 2 = 1 + kSq q ^ 2 := Real.sq_sqrt (by positivity)
  have hn (u : ℝ → Fn D) t q : ‖lift u t q‖ ^ 2 = (1 + kSq q ^ 2) * ‖u t q‖ ^ 2 := by
    simp only [lift, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hc]
  have hp (x y : ℂ) q :
      2 * (conj ((c q : ℂ) * x) * ((c q : ℂ) * y)).re =
        (1 + kSq q ^ 2) * (2 * (conj x * y).re) := by
    rw [map_mul, Complex.conj_ofReal,
      show ((c q : ℂ) * conj x) * ((c q : ℂ) * y) = ((c q ^ 2 : ℝ) : ℂ) * (conj x * y)
        by push_cast; ring, hc, Complex.re_ofReal_mul]
    ring
  have hlo t (ht : t ∈ Icc 0 T) :
      Summable (fun q => w q * ‖lift h t q‖ ^ 2) ∧
        (∑' q, w q * ‖lift h t q‖ ^ 2) ≤ 4 * Ah := by
    have hw (q : Mom D) : (1 + kSq q) * (1 + kSq q ^ 2) ≤ 4 * (1 + kSq q ^ 3) := by
      let x := kSq q
      have hx : 0 ≤ x := kSq_nonneg _
      change (1 + x) * (1 + x ^ 2) ≤ 4 * (1 + x ^ 3)
      rcases le_total x 1 with h | h
      · nlinarith [mul_nonneg hx (sub_nonneg.mpr h), pow_nonneg hx 3]
      · nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h), mul_nonneg hx (sub_nonneg.mpr h)]
    have hle q : w q * ‖lift h t q‖ ^ 2 ≤ 4 * ((1 + kSq q ^ 3) * ‖h t q‖ ^ 2) := by
      rw [hn]
      calc _ = ((1 + kSq q) * (1 + kSq q ^ 2)) * ‖h t q‖ ^ 2 := by dsimp [w]; ring
        _ ≤ (4 * (1 + kSq q ^ 3)) * ‖h t q‖ ^ 2 := mul_le_mul_of_nonneg_right (hw q) (sq_nonneg _)
        _ = _ := by ring
    have hs := Summable.of_nonneg_of_le (fun q => mul_nonneg (bracket_pos q).le (sq_nonneg _))
      hle ((hh t ht).1.mul_left 4)
    refine ⟨hs, (hs.tsum_le_tsum hle ((hh t ht).1.mul_left 4)).trans ?_⟩
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hh t ht).2 (by norm_num)
  have hhi t (ht : t ∈ Icc 0 T) :
      Summable (fun q => (w q)⁻¹ * ‖lift g t q‖ ^ 2) ∧
        (∑' q, (w q)⁻¹ * ‖lift g t q‖ ^ 2) ≤ Ag := by
    have hle q : (w q)⁻¹ * ‖lift g t q‖ ^ 2 ≤ (1 + kSq q ^ 1) * ‖g t q‖ ^ 2 := by
      rw [inv_mul_le_iff₀ (bracket_pos q), hn, pow_one]
      nlinarith [mul_nonneg (kSq_nonneg q) (sq_nonneg ‖g t q‖)]
    have hs := Summable.of_nonneg_of_le (fun q => mul_nonneg (inv_nonneg.mpr (bracket_pos q).le)
      (sq_nonneg _)) hle (hg t ht).1
    exact ⟨hs, (hs.tsum_le_tsum hle (hg t ht).1).trans (hg t ht).2⟩
  have hH := ForMathlib.weighted_lions_magenes_of_uniform_deriv hT w one_le_bracket
    (lift h) (lift g) (fun q t ht => (hd q t ht).const_mul (c q : ℂ)) hlo hhi
  have hG := ForMathlib.weighted_lions_magenes_of_uniform_deriv hT w one_le_bracket g F hd'
    (fun t ht => by simpa only [MemHs, normHsSq, pow_one, w] using hg t ht)
    (fun t ht => by simpa only [MemHsB, normHsBSq, Real.rpow_neg_one, w] using hf t ht)
  simp only [lift, hp] at hH
  refine ⟨fun t ht => ⟨hH.1 t ht, hG.1 t ht⟩, hH.2.1, hG.2.1, fun t ht => ⟨?_, hG.2.2 t ht⟩⟩
  have hh' := hH.2.2 t ht
  change (∑' q, ‖lift h t q‖ ^ 2) - (∑' q, ‖lift h 0 q‖ ^ 2) = _ at hh'
  simpa only [hn, normHsSq] using hh'

end DFT.Continuum.Torus.TimeDependent.Density
