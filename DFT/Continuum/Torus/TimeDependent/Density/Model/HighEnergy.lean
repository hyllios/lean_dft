/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Model.Commutator

/-!
# Dissipation at order three for the illustrative model

## Main results

* `model_H3_rate_bound` gives the negative half of the full H² current square for
  the untruncated cubic rate, with a uniform quartic H³ remainder.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex Filter Topology
open scoped ComplexConjugate
variable {D : ℕ}

private theorem current_square {A d : Fn D} (hA : MemHs 2 A) (hd : MemHs 2 d) :
    (∑' q, ((kSq q ^ 2 : ℝ) : ℂ) * (conj ((A - d) q) * d q)).re ≤
      2 * normHsSq 2 A - 7/8 * normHsSq 2 d + 7/8 * normL2Sq d := by
  let f q := ((kSq q ^ 2 : ℝ) : ℂ) * (conj ((A - d) q) * d q)
  have hM := (model_weighted_pair (fun q => 1 + kSq q ^ 2) (fun q => by positivity)
    (hA.sub hd) hd).1
  have hs : Summable f := Summable.of_norm_bounded hM fun q => by
    simp only [f, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), Complex.norm_conj]
    gcongr
    linarith
  have hpt q : (f q).re ≤ 2 * ((1 + kSq q ^ 2) * ‖A q‖ ^ 2) -
      7/8 * ((1 + kSq q ^ 2) * ‖d q‖ ^ 2) + 7/8 * ‖d q‖ ^ 2 := by
    have hpair := (Complex.re_le_norm (conj (A q) * d q))
    rw [norm_mul, Complex.norm_conj] at hpair
    have h0 : (conj (A q) * d q).re ≤ 2 * ‖A q‖ ^ 2 + (1/8) * ‖d q‖ ^ 2 := by
      nlinarith [sq_nonneg (4 * ‖A q‖ - ‖d q‖)]
    dsimp only [f]
    rw [Complex.re_ofReal_mul, Pi.sub_apply, map_sub, sub_mul, Complex.sub_re, Complex.conj_mul',
      ← ofReal_pow, ofReal_re]
    nlinarith [mul_le_mul_of_nonneg_left h0 (sq_nonneg (kSq q)), sq_nonneg ‖A q‖]
  change (∑' q, f q).re ≤ _
  rw [Complex.re_tsum hs]
  apply ((Complex.hasSum_re hs.hasSum).summable.tsum_le_tsum hpt
    (((hA.mul_left 2).sub (hd.mul_left _)).add (hd.memL2.mul_left _))).trans_eq
  rw [((hA.mul_left 2).sub (hd.mul_left _)).tsum_add (hd.memL2.mul_left _),
    (hA.mul_left 2).tsum_sub (hd.mul_left _), tsum_mul_left, tsum_mul_left, tsum_mul_left]
  rfl

/-- The coefficient potential V+|∇ψ|²−div j in the one-particle model. -/
noncomputable def modelPotential (V : Fn D) (ψ : Wf 1 D) : Fn D :=
  V + modelGradSq ψ - divCurrent ψ

/-- The dissipative estimate of line 550. The H³ norm is the ordinary inhomogeneous
Fourier norm and the negative term is the full inhomogeneous H² norm. The rate is
the limit of the differentiated cubic kinetic energy with the squared cutoff. -/
theorem model_H3_rate_bound (hD : D ≤ 3) :
    ∃ C ≥ (0 : ℝ), ∀ (V : Fn D) (ψ : Wf 1 D), IsReal V → MemHs 2 V → MemHsN 3 ψ →
      MemHs 2 (divCurrent ψ) → ∀ r : ℝ,
      Tendsto (fun n : ℕ => rgD 0 0 n (modelPotential V ψ) ψ -
        rgD 0 0 0 (modelPotential V ψ) ψ) atTop (𝓝 r) →
      r ≤ -(1/2) * normHsSq 2 (divCurrent ψ) +
        C * normHsSq 2 V + C * normHsSqN 3 ψ ^ 2 := by
  obtain ⟨K, hK, hrate⟩ := model_commutator_limit_bound hD
  obtain ⟨G, hG, hgrad⟩ := modelGradSq_bound hD
  obtain ⟨J, hJ, hdj⟩ := du_divCurrent_bound (N := 1) hD
  let C := 5 + 5 * G + 16 * J + 2 * K ^ 2
  refine ⟨C, by dsimp [C]; positivity, fun V ψ hVr hV hψ hd r hr => ?_⟩
  let g := modelGradSq ψ
  let d := divCurrent ψ
  let A := V + g
  let W := modelPotential V ψ
  let E := normHsSqN 3 ψ
  have hE : 0 ≤ E := ne_normHsSqN_nonneg _ _
  obtain ⟨hg,hgb⟩ := hgrad ψ hψ
  have hA : MemHs 2 A := by simpa [A, sub_neg_eq_add] using hV.sub hg.neg
  have hW : MemHs 2 W := hA.sub hd
  have hgr : IsReal g := by
    intro q
    simp only [g, modelGradSq, Finset.sum_apply, map_sum,
      fun j => isReal_density (derivCoeff ψ j) q]
  have hWr : IsReal W := by
    apply IsReal.sub _ (isReal_divCurrent ψ)
    intro q
    simp only [Pi.add_apply, hVr q, hgr q, map_add, g]
  have hcom := (abs_le.mp (hrate W ψ hWr hW hψ hd r hr)).2
  have hpair := current_square hA hd
  have hWb := du_normHsSq_sub_le hA hd
  have hAb : normHsSq 2 A ≤ 2 * normHsSq 2 V + 2 * normHsSq 2 g := by
    simpa [A, sub_neg_eq_add, du_normHsSq_neg] using du_normHsSq_sub_le hV hg.neg
  have hw0 := nx_normHsSq_nonneg 2 W
  have hY : K * √(normHsSq 2 W) * E ≤ (1/8) * normHsSq 2 W + 2 * K ^ 2 * E ^ 2 := by
    nlinarith [sq_nonneg (√(normHsSq 2 W) - 4 * K * E), Real.sq_sqrt hw0]
  obtain ⟨hm12, hb12⟩ := model_H12_le hψ
  obtain ⟨hd1, hdb⟩ := hdj ψ hm12
  have hdb' : normL2Sq d ≤ 16 * J * E ^ 2 := by
    apply ((nx_normL2Sq_le_H1 hd1).trans hdb).trans
    calc _ ≤ J * (4 * E) ^ 2 := mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (du_normH12Sq_nonneg _) hb12 2) hJ
      _ = _ := by ring
  change r - _ ≤ K * √(normHsSq 2 W) * E at hcom
  change normHsSq 2 W ≤ _ at hWb
  change normHsSq 2 g ≤ G * E ^ 2 at hgb
  change (∑' q, ((kSq q ^ 2 : ℝ) : ℂ) * (conj (W q) * d q)).re ≤ _ at hpair
  change r - (∑' q, ((kSq q ^ 2 : ℝ) : ℂ) * (conj (W q) * d q)).re ≤ _ at hcom
  change r ≤ -(1/2) * normHsSq 2 d + C * normHsSq 2 V + C * E ^ 2
  have hV0 := nx_normHsSq_nonneg 2 V
  have hd0 := nx_normHsSq_nonneg 2 d
  dsimp only [C]
  nlinarith [mul_nonneg hG hV0, mul_nonneg hJ hV0, mul_nonneg (sq_nonneg K) hV0,
    mul_nonneg hG (sq_nonneg E), mul_nonneg hJ (sq_nonneg E), sq_nonneg E]

end DFT.Continuum.Torus.TimeDependent.Density
