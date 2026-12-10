/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Analysis.SpecialFunctions.Lifshitz
import Mathlib.Analysis.PSeries

/-!
# Nonretarded Hamaker law for dielectric half-spaces

The dielectric data are relative permittivities sampled at the nonnegative Matsubara
frequencies. The vacuum gap is measured by `D` and `θ` denotes the thermal energy.

## Main results

* `HalfSpacePair.absolute_convergence` proves absolute convergence of both frequency sums.
* `HalfSpacePair.freeEnergyPerArea_eq` gives the inverse-square law.
* `HalfSpacePair.hamaker_nonneg` and `HalfSpacePair.hamaker_pos_iff` characterize its sign.
-/

open Real Set MeasureTheory

namespace QM.Dispersion

/-- Two dielectric responses at imaginary Matsubara frequencies. -/
structure HalfSpacePair where
  left : ℕ → ℝ
  right : ℕ → ℝ
  left_ge_one : ∀ n, 1 ≤ left n
  right_ge_one : ∀ n, 1 ≤ right n

namespace HalfSpacePair

variable (p : HalfSpacePair)

/-- Electrostatic reflection amplitude at a dielectric-vacuum interface. -/
noncomputable def reflection (ε : ℝ) : ℝ := (ε - 1) / (ε + 1)

/-- Round-trip reflection product. -/
noncomputable def contrast (n : ℕ) : ℝ := reflection (p.left n) * reflection (p.right n)

private lemma reflection_bounds {ε : ℝ} (h : 1 ≤ ε) :
    0 ≤ reflection ε ∧ reflection ε < 1 := by
  unfold reflection
  exact ⟨div_nonneg (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

lemma contrast_bounds (n : ℕ) : 0 ≤ p.contrast n ∧ p.contrast n < 1 := by
  obtain ⟨hl, hl'⟩ := reflection_bounds (p.left_ge_one n)
  obtain ⟨hr, hr'⟩ := reflection_bounds (p.right_ge_one n)
  exact ⟨mul_nonneg hl hr, (mul_le_of_le_one_right hl hr'.le).trans_lt hl'⟩

/-- Weight of a term in the primed Matsubara sum. -/
noncomputable def weight (n : ℕ) : ℝ := if n = 0 then 1 / 2 else 1

lemma weight_bounds (n : ℕ) : 0 < weight n ∧ weight n ≤ 1 := by
  unfold weight
  split <;> norm_num

/-- Summable majorant for the normalized trilogarithm series. -/
noncomputable def cubeTerm (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1) ^ 3

lemma cube_summable : Summable cubeTerm := by
  unfold cubeTerm
  simpa using (summable_nat_add_iff (f := fun k : ℕ => 1 / (k : ℝ) ^ 3) 1).2
    (Real.summable_one_div_nat_pow.mpr (by decide))

private lemma trilog_bounds {a : ℝ} (h : 0 ≤ a) (h' : a ≤ 1) :
    a ≤ Lifshitz.trilog a ∧ Lifshitz.trilog a ≤ a * ∑' k, cubeTerm k := by
  let f (k : ℕ) := a ^ (k + 1) / ((k : ℝ) + 1) ^ 3
  have hn (k : ℕ) : 0 ≤ f k := by dsimp [f]; positivity
  have hb (k : ℕ) : f k ≤ a * cubeTerm k := by
    simp only [f, cubeTerm, mul_one_div, pow_succ]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left h (pow_le_one₀ h h')) (by positivity)
  have hs := (cube_summable.mul_left a).of_nonneg_of_le hn hb
  exact ⟨by simpa [f, Lifshitz.trilog] using hs.le_tsum 0 (fun k _ => hn k),
    by simpa [tsum_mul_left, f, Lifshitz.trilog] using
         hs.tsum_le_tsum hb (cube_summable.mul_left a)⟩

/-- Weighted coefficient at one Matsubara frequency. -/
noncomputable def coefficientTerm (n : ℕ) : ℝ := weight n * Lifshitz.trilog (p.contrast n)

/-- Weighted momentum integral at one Matsubara frequency. -/
noncomputable def energyTerm (D : ℝ) (n : ℕ) : ℝ :=
  weight n * ∫ q in Ioi (0 : ℝ), q * log (1 - p.contrast n * exp (-(2 * D * q)))

/-- Finite-temperature Hamaker coefficient. -/
noncomputable def hamaker (θ : ℝ) : ℝ := 3 * θ / 2 * ∑' n, p.coefficientTerm n

/-- Nonretarded free energy per unit area. -/
noncomputable def freeEnergyPerArea (θ D : ℝ) : ℝ := θ / (2 * π) * ∑' n, p.energyTerm D n

private lemma coefficient_nonneg (n : ℕ) : 0 ≤ p.coefficientTerm n := by
  obtain ⟨h, h'⟩ := p.contrast_bounds n
  exact mul_nonneg (weight_bounds n).1.le (h.trans (trilog_bounds h h'.le).1)

private lemma coefficient_summable (hs : Summable p.contrast) : Summable p.coefficientTerm := by
  refine (hs.mul_right (∑' k, cubeTerm k)).of_nonneg_of_le p.coefficient_nonneg fun n => ?_
  obtain ⟨h, h'⟩ := p.contrast_bounds n
  obtain ⟨hl, hu⟩ := trilog_bounds h h'.le
  exact (mul_le_of_le_one_left (h.trans hl) (weight_bounds n).2).trans hu

private lemma energyTerm_eq {D : ℝ} (hD : 0 < D) (n : ℕ) :
    p.energyTerm D n = p.coefficientTerm n * (-(4 * D ^ 2)⁻¹) := by
  obtain ⟨h, h'⟩ := p.contrast_bounds n
  rw [energyTerm, Lifshitz.integral_Ioi_mul_log_one_sub_mul_exp h h' hD, coefficientTerm]
  ring

theorem absolute_convergence (hs : Summable p.contrast) {D : ℝ} (hD : 0 < D) :
    (Summable fun n => ‖p.coefficientTerm n‖) ∧ (Summable fun n => ‖p.energyTerm D n‖) := by
  have hc := p.coefficient_summable hs
  exact ⟨hc.norm, by simpa only [p.energyTerm_eq hD] using (hc.mul_right (-(4 * D ^ 2)⁻¹)).norm⟩

theorem freeEnergyPerArea_eq {D : ℝ} (hD : 0 < D) (θ : ℝ) :
    p.freeEnergyPerArea θ D = -p.hamaker θ / (12 * π * D ^ 2) := by
  simp only [freeEnergyPerArea, hamaker, p.energyTerm_eq hD, tsum_mul_right]
  field_simp
  ring

theorem hamaker_nonneg {θ : ℝ} (hθ : 0 ≤ θ) : 0 ≤ p.hamaker θ := by
  exact mul_nonneg (by positivity) (tsum_nonneg p.coefficient_nonneg)

theorem hamaker_pos_iff {θ : ℝ} (hθ : 0 < θ) (hs : Summable p.contrast) :
    0 < p.hamaker θ ↔ ∃ n, 0 < p.contrast n := by
  constructor
  · contrapose!
    intro h
    have hz (n : ℕ) : p.contrast n = 0 := le_antisymm (h n) (p.contrast_bounds n).1
    simp [hamaker, coefficientTerm, hz, Lifshitz.trilog]
  · rintro ⟨n, hn⟩
    have ht := (trilog_bounds hn.le (p.contrast_bounds n).2.le).1
    exact mul_pos (by positivity) ((p.coefficient_summable hs).tsum_pos p.coefficient_nonneg n
      (mul_pos (weight_bounds n).1 (hn.trans_le ht)))

end HalfSpacePair
end QM.Dispersion
