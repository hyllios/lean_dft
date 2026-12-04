/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Literal.RealExponents

/-!
# Elliptic transposition at the lower endpoint of Lemma 3.2

## Main results

* `hasSum_kAct_transpose` gives the action of the distribution `K_ρ u` for an L² trial
  function on every H² test function. The test function's image is the L² realization
  of the weak operator identified by `kAct_eq_iff_weakForm`. The weighted summability
  hypothesis follows from `ke_l1_le_H4` at the density regularity of Lemma 3.2.

All public statements are pending approval.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open MeasureTheory ForMathlib
open scoped ComplexConjugate
variable {D : ℕ}

/-- Pairing the distributional elliptic image of an L² function with an H² test agrees
with integrating the original function against the elliptic image of the test. -/
theorem hasSum_kAct_transpose {ρ u v : Fn D}
    (hρ : Summable fun m => (1 + kSq m) * ‖ρ m‖) (hr : IsReal ρ)
    (hu : MemL2 u) (hv : MemHs 2 v) :
    HasSum (fun m => conj (v m) * kAct ρ u m)
      (∫ x, conj (fnToL2 (kAct ρ v) (ke_kAct_bound hρ hv).1 x) *
        fnToL2 u hu x ∂torusMeasure (Fin D)) := by
  let A (m : Mom D) := (1 + kSq m) * ‖ρ m‖
  let B (m : Mom D) := (1 + kSq m) * ‖v m‖
  have ha (m) : 0 ≤ A m := mul_nonneg (bracket_pos m).le (norm_nonneg _)
  have hb : Summable fun m => B m ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun m => ?_) (hv.mul_left 2)
    dsimp [B]
    rw [mul_pow]
    nlinarith [mul_nonneg (sq_nonneg (kSq m - 1)) (sq_nonneg ‖v m‖)]
  have hrow {a c : Mom D → ℝ} (ha : ∀ m, 0 ≤ a m) (has : Summable a)
      (hc : ∀ m, 0 ≤ c m) (hcs : Summable c) :
      Summable fun p : Mom D × Mom D => a (p.1 - p.2) * c p.1 := by
    have hs : Summable fun m => ‖((a m : ℝ) : ℂ)‖ := by
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha _)] using has
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha _)] using
      (ne_summable_conv_prod (ρ := fun m => (a m : ℂ)) hs hc hcs)
  have hB := hrow ha hρ (fun m => sq_nonneg (B m)) hb
  have hU := (hrow (a := fun m => A (-m)) (fun m => ha _) (hρ.comp_injective neg_injective)
    (fun m => sq_nonneg ‖u m‖) hu).prod_symm
  let t (m q : Mom D) := conj (v m) * ((kDot m q : ℂ) * ρ (m - q) * u q)
  have ht : Summable (Function.uncurry t) := by
    refine Summable.of_norm_bounded (hB.add hU) fun ⟨m, q⟩ => ?_
    change ‖t m q‖ ≤ A (m - q) * B m ^ 2 + A (-(q - m)) * ‖u q‖ ^ 2
    rw [neg_sub]
    calc ‖t m q‖ ≤ ‖v m‖ * (((1 + kSq m) * (2 * (1 + kSq (m - q)))) * ‖ρ (m - q)‖ * ‖u q‖) := by
          simp only [t, norm_mul, Complex.norm_conj]
          gcongr
          exact paper_aux_kDot_le m q
      _ = A (m - q) * (2 * B m * ‖u q‖) := by dsimp [A, B]; ring
      _ ≤ _ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (B m - ‖u q‖)]) (ha _)
  have hL (m) : (∑' q, t m q) = conj (v m) * kAct ρ u m := tsum_mul_left
  have hR (q) : (∑' m, t m q) = conj (kAct ρ v q) * u q := by
    rw [kAct, Complex.conj_tsum, ← tsum_mul_right]
    refine tsum_congr fun m => ?_
    have hreal : conj (ρ (q - m)) = ρ (m - q) := by rw [← hr, neg_sub]
    simp only [t, map_mul, Complex.conj_ofReal, hreal, ne_kDot_comm q m]
    ring
  have hsum := ht.prod.hasSum
  have heq := ht.tsum_comm
  simp only [hL, hR] at heq
  rw [show (∫ x, conj (fnToL2 (kAct ρ v) (ke_kAct_bound hρ hv).1 x) *
    fnToL2 u hu x ∂torusMeasure (Fin D)) = _ from
    integral_conj_mul_ofCoeff (kAct ρ v) u (ke_kAct_bound hρ hv).1 hu, heq]
  simpa only [Function.uncurry_apply_pair, hL] using hsum

end DFT.Continuum.Torus.TimeDependent.Density
