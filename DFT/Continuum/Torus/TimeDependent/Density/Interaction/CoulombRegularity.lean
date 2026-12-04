/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Krho.Estimate
import ForMathlib.Analysis.Fourier.TorusPosition
import ForMathlib.Analysis.Fourier.TorusSobolevBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# External Coulomb fields and density cusps

## Main results

* `periodicCoulombCoeff_regularity` tests the point-charge Fourier series in L² and H².
* `memH2_essentially_bounded` excludes locally essentially unbounded external fields.
* `hydrogen_cusp_not_memH4` excludes the local hydrogenic profile of Remark 2.7.
  Statements pending approval.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open MeasureTheory Filter ForMathlib Complex UnitAddTorus
open scoped Topology

/-- The periodic Coulomb series in dimension three with the zero Fourier mode set to zero. -/
noncomputable def periodicCoulombCoeff (m : Mom 3) : ℂ := ↑(4 * Real.pi / kSq m)

-- The two lattice summability estimates include polynomial inequalities with cleared denominators.
set_option maxHeartbeats 650000 in
/-- The periodic point-charge field (TeX 335 and 421) lies in L² and is outside H². -/
theorem periodicCoulombCoeff_regularity : MemL2 periodicCoulombCoeff ∧ ¬MemHs 2 periodicCoulombCoeff := by
  let A := 4 * Real.pi
  have hA : 0 < A := by dsimp [A]; positivity
  have hk (m : Mom 3) (h : m ≠ 0) : 1 ≤ kSq m := by
    have := ke_four_pi_sq_le_kSq h
    nlinarith [Real.pi_gt_three]
  have he (m : Mom 3) : ‖periodicCoulombCoeff m‖ ^ 2 = (A / kSq m) ^ 2 := by
    simp [periodicCoulombCoeff, A, Complex.norm_real, abs_of_nonneg (kSq_nonneg _)]
  constructor
  · refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun m => ?_)
      ((du_summable_inv_H2 (D := 3) (by decide)).mul_left (2 * A ^ 2))
    rw [he]
    by_cases h : m = 0
    · subst m
      simp [kSq, sq_nonneg]
    · have hp := hk m h
      have hpos : 0 < kSq m := by linarith
      have hden : 0 < 1 + kSq m ^ 2 := by positivity
      change _ ≤ 2 * A ^ 2 * (1 + kSq m ^ 2)⁻¹
      field_simp
      nlinarith [mul_nonneg (sq_nonneg A) (by nlinarith : 0 ≤ kSq m ^ 2 - 1)]
  · intro hf
    let q : Mom 3 := 0
    have one : Summable (Pi.single q (A ^ 2) : Mom 3 → ℝ) := by
      exact (hasSum_single (f := (Pi.single q (A ^ 2) : Mom 3 → ℝ)) q
        (fun m hm => by simp [Pi.single_eq_of_ne hm])).summable
    have hconst : Summable (fun _ : Mom 3 => A ^ 2) := by
      have hsum : Summable (fun m => (1 + kSq m ^ 2) * ‖periodicCoulombCoeff m‖ ^ 2) := hf
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun m => ?_) (hsum.add one)
      change _ ≤ (1 + kSq m ^ 2) * ‖periodicCoulombCoeff m‖ ^ 2 + (Pi.single q (A ^ 2) : Mom 3 → ℝ) m
      rw [he]
      by_cases h : m = 0
      · subst m
        simp [q, kSq]
      · have hpos : 0 < kSq m := lt_of_lt_of_le zero_lt_one (hk m h)
        rw [Pi.single_eq_of_ne (show m ≠ q from h), add_zero]
        field_simp
        nlinarith [sq_nonneg A]
    have := Finite.of_summable_const (sq_pos_of_pos hA) hconst
    exact not_finite (Mom 3)

/-- In the dimensions of the paper, every H² field has a bounded representative a.e. -/
theorem memH2_essentially_bounded {D : ℕ} (hD : D ≤ 3) (f : TorusL2 (Fin D))
    (hf : MemHs 2 (mFourierCoeff f)) : ∃ C : ℝ, ∀ᵐ x ∂torusMeasure (Fin D), ‖f x‖ ≤ C := by
  let c := mFourierCoeff f
  have hs := summable_of_memHs_two hD hf
  refine ⟨∑' m, ‖c m‖, ?_⟩
  have he : f = ContinuousMap.toLp 2 (torusMeasure (Fin D)) ℂ (contOfCoeff c hs) :=
    (ofCoeff_mFourierCoeff f).symm.trans (fnToL2_eq_toLp c hs hf.memL2)
  have hae := ContinuousMap.coeFn_toLp (p := 2) (μ := torusMeasure (Fin D)) (𝕜 := ℂ)
    (contOfCoeff c hs)
  filter_upwards [hae] with x hx
  calc ‖f x‖ = ‖contOfCoeff c hs x‖ := by rw [he]; exact congrArg norm hx
    _ ≤ _ := ke_norm_contOfCoeff_le hs x

/-- The canonical H⁴ representative is differentiable along any axis through the origin. -/
theorem memH4_differentiable_axis {D : ℕ} (hD : D ≤ 3) {f : Fn D} (hf : MemHs 4 f)
    (a : Fin D) (t : ℝ) : DifferentiableAt ℝ (fun u : ℝ => pointValue f (Pi.single a u)) t := by
  obtain ⟨_, _, hb⟩ := ke_l1_le_H4 hD
  have hw := (hb f hf).1
  let k (m : Mom D) := (kComp m a : ℂ) * I
  let g (m : Mom D) (u : ℝ) := f m * exp ((u : ℂ) * k m)
  let g' (m : Mom D) (u : ℝ) := f m * (exp ((u : ℂ) * k m) * k m)
  have hg (m) (u : ℝ) : HasDerivAt (g m) (g' m u) u := by
    simpa [g, g', Complex.ofRealCLM_apply] using
      (((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const (k m)).cexp.const_mul (f m))
  have hn (m) (u : ℝ) : ‖exp ((u : ℂ) * k m)‖ = 1 := by
    dsimp [k]
    rw [← mul_assoc, ← Complex.ofReal_mul, norm_exp_ofReal_mul_I]
  have h := hasDerivAt_tsum (u := fun m => ‖(kComp m a : ℂ) * f m‖)
    (summable_norm_iff.mpr (ke_summable_kComp hw a).1) hg
    (fun m u => by
      simp only [g', norm_mul, hn, one_mul]
      simp [k, mul_comm])
    (y₀ := 0) (by simpa [g] using ke_summable_of_l1 hw) t
  convert h.differentiableAt using 1
  funext u
  unfold pointValue
  apply tsum_congr
  intro m
  dsimp [g, k, kComp]
  congr 2
  rw [Finset.sum_eq_single a]
  · simp
    ring
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

/-- The local hydrogenic model of Remark 2.7 is incompatible with H⁴ at the cusp.
A single coordinate line through the nucleus suffices. -/
theorem hydrogen_cusp_not_memH4 {D : ℕ} (hD : D ≤ 3) {f : Fn D} (a : Fin D)
    (hc : (fun u : ℝ => (pointValue f (Pi.single a u)).re) =ᶠ[𝓝 0]
      (fun u => Real.exp (-|u|))) : ¬MemHs 4 f := by
  intro hf
  have hd := (Complex.reCLM.differentiableAt.comp 0 (memH4_differentiable_axis hD hf a 0))
  have hreal : DifferentiableAt ℝ (fun u : ℝ => Real.exp (-|u|)) 0 :=
    hd.congr_of_eventuallyEq hc.symm
  have hl := (hreal.log (by positivity)).neg
  exact not_differentiableAt_abs_zero (by simpa [Function.comp_def] using hl)

end DFT.Continuum.Torus.TimeDependent.Density
