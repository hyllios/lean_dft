/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.Wick.Interaction
import QM.Green.Wick.Coefficients

/-!
# Connected Wick diagrams for the first two Matsubara coupling coefficients

The external annihilator at τ splits the first-order interval into two pieces and the
second-order time triangle into three regions. The contractions retain their matrix order
at coincident external times.

## Main results

* `matsubara_coeff_one_wick` integrates the four connected one-vertex contractions.
* `matsubara_coeff_two_wick` integrates the eighty connected two-vertex contractions.
-/

namespace QM.Green.Wick

open Matrix QM.ManyBody QM.Finite

variable {M : ℕ} {h : Matrix (Fin M) (Fin M) ℂ}

/-- First Matsubara coefficient for a two-body perturbation in the site basis. -/
theorem matsubara_coeff_one_wick (hh : h.IsHermitian) (v : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (a b : Fin M) (β τ : ℝ) :
    couplingCoeff (matsubaraCoupling (oneBody h) (twoBody v) (ann a) (cre b) β τ) 1 =
      (∫ u in (0 : ℝ)..τ, wickOne hh v a b β τ u 0) +
      (∫ u in τ..β, wickOne hh v a b β τ u 1) := by
  rw [centered_coeff_one (oneBody_isHermitian hh)]
  apply congrArg₂ (· + ·)
  · exact intervalIntegral.integral_congr fun u _ => wick_integrand_one hh v a b β τ u 0
  · exact intervalIntegral.integral_congr fun u _ => wick_integrand_one hh v a b β τ u 1

/-- Second Matsubara coefficient, with both vertices after the external annihilator in the
word, one on either side, or both before it. Each region uses labelled vertices in decreasing
time order, so its ordered integral includes the Taylor factorial. -/
theorem matsubara_coeff_two_wick (hh : h.IsHermitian) (v : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (a b : Fin M) (β τ : ℝ) :
    couplingCoeff (matsubaraCoupling (oneBody h) (twoBody v) (ann a) (cre b) β τ) 2 =
      -((∫ u in (0 : ℝ)..τ, ∫ w in (0 : ℝ)..u, wickTwo hh v a b β τ u w 0) +
        (∫ u in τ..β, ∫ w in (0 : ℝ)..τ, wickTwo hh v a b β τ u w 1) +
        (∫ u in τ..β, ∫ w in τ..u, wickTwo hh v a b β τ u w 2)) := by
  rw [centered_coeff_two (oneBody_isHermitian hh)]
  apply congrArg Neg.neg
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · exact intervalIntegral.integral_congr fun u _ =>
      intervalIntegral.integral_congr fun w _ => wick_integrand_two hh v a b β τ u w 0
  · exact intervalIntegral.integral_congr fun u _ =>
      intervalIntegral.integral_congr fun w _ => wick_integrand_two hh v a b β τ u w 1
  · exact intervalIntegral.integral_congr fun u _ =>
      intervalIntegral.integral_congr fun w _ => wick_integrand_two hh v a b β τ u w 2

end QM.Green.Wick
