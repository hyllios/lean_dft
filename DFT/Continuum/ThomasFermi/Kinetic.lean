/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.LiebOxford.Decomposition
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities

/-!
# Quantitative convexity of the Thomas–Fermi kinetic energy

The natural Hilbert coordinate is the square root of the local
kinetic density. It controls compactness of minimizing sequences.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology
open QM.ManyBody.LiebOxford (X)

namespace DFT.Continuum.ThomasFermi
noncomputable section

/-- Square root of the local kinetic density in units of its prefactor. -/
def root (a : ℝ) := a ^ (5 / 6 : ℝ)

/-- Local kinetic density in the same units. -/
def power (a : ℝ) := a ^ (5 / 3 : ℝ)

theorem root_sq {a : ℝ} (ha : 0 ≤ a) : root a ^ 2 = power a := by
  unfold root power
  rw [← Real.rpow_mul_natCast ha]
  norm_num

theorem kinetic_tangent {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 / 3 * (root a - root b) ^ 2 ≤
      power a - power b - 5 / 3 * b ^ (2 / 3 : ℝ) * (a - b) := by
  have h := Real.geom_mean_le_arith_mean2_weighted
    (by norm_num : (0 : ℝ) ≤ 1 / 5) (by norm_num : (0 : ℝ) ≤ 4 / 5)
    (Real.rpow_nonneg ha (5 / 3)) (mul_nonneg (Real.rpow_nonneg ha (5 / 6))
      (Real.rpow_nonneg hb (5 / 6))) (by norm_num)
  rw [Real.mul_rpow (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _),
    ← Real.rpow_mul ha, ← Real.rpow_mul ha, ← Real.rpow_mul hb, ← mul_assoc,
    ← Real.rpow_add_of_nonneg ha (by norm_num) (by norm_num),
    show (5 / 3 : ℝ) * (1 / 5) + 5 / 6 * (4 / 5) = 1 by norm_num,
    Real.rpow_one, show (5 / 6 : ℝ) * (4 / 5) = 2 / 3 by norm_num] at h
  have he : b ^ (2 / 3 : ℝ) * b = power b := by
    unfold power
    rw [show (5 / 3 : ℝ) = 2 / 3 + 1 by norm_num,
      Real.rpow_add_of_nonneg hb (by norm_num) (by norm_num), Real.rpow_one]
  have hx := root_sq ha
  have hy := root_sq hb
  change a * b ^ (2 / 3 : ℝ) ≤ 1 / 5 * power a + 4 / 5 * (root a * root b) at h
  linarith only [hx, hy, h, he]

theorem midpoint {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    power ((a + b) / 2) + (root a - root b) ^ 2 / 6 ≤ (power a + power b) / 2 := by
  have hm : 0 ≤ (a + b) / 2 := by positivity
  linarith only [kinetic_tangent ha hm, kinetic_tangent hb hm,
    sq_nonneg (root a + root b - 2 * root ((a + b) / 2))]

/-- Nonnegative densities of finite mass and kinetic energy. -/
structure Trial (ρ : X → ℝ) : Prop where
  meas : Measurable ρ
  nn : ∀ x, 0 ≤ ρ x
  mass : Integrable ρ
  kin : Integrable fun x => power (ρ x)

/-- Arithmetic mean of two densities. -/
def avg (ρ σ : X → ℝ) (x : X) := (ρ x + σ x) / 2

variable {ρ σ : X → ℝ}

theorem power_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ power a := Real.rpow_nonneg ha _

theorem Trial.zero : Trial (fun _ => 0) := by
  refine ⟨measurable_const, fun _ => le_rfl, integrable_zero _ _ _, ?_⟩
  simp [power, Real.zero_rpow (by norm_num : (5 / 3 : ℝ) ≠ 0)]

theorem Trial.average (h : Trial ρ) (k : Trial σ) : Trial (avg ρ σ) := by
  have hm : Measurable (avg ρ σ) := (h.meas.add k.meas).div_const _
  have hn (x) : 0 ≤ avg ρ σ x := div_nonneg (add_nonneg (h.nn _) (k.nn _)) (by norm_num)
  refine ⟨hm, hn, (h.mass.add k.mass).div_const _, ?_⟩
  refine ((h.kin.add k.kin).div_const 2).mono_nonneg
    (by unfold power; fun_prop) (.of_forall fun x => power_nonneg (hn x)) ?_
  exact .of_forall fun x => (le_add_of_nonneg_right
    (div_nonneg (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 6))).trans (midpoint (h.nn x) (k.nn x))

end
end DFT.Continuum.ThomasFermi
