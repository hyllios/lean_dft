/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.Torus.Grid.Orthogonal
import QM.ManyBody.Torus.Ring.HeatTraceLimit
import QM.ManyBody.Torus.Ring.DiscreteKinetic

/-! # Exact difference symbol and uniform kinetic comparison -/

open Filter Topology MeasureTheory ForMathlib UnitAddTorus Finset
open DFT.Continuum.Torus.GroundState QM.ManyBody.Torus.Ring
open scoped Real ComplexConjugate InnerProductSpace ENNReal

namespace DFT.Continuum.Torus.Grid
noncomputable section

variable {N n spin b : ℕ}

/-- Discrete kinetic energy in one coordinate. -/
def symbol (b : ℕ) (k : ℤ) := 4 * (sites b : ℝ) ^ 2 * Real.sin (π * k / sites b) ^ 2

lemma symbol_phase (b : ℕ) (k : Fin N → ℤ) (j : Fin N) :
    (sites b : ℝ) ^ 2 * ‖mFourier k (step b j) - 1‖ ^ 2 = symbol b (k j) := by
  rw [character_step, fourier_coe_apply]
  have he : 2 * (π : ℂ) * Complex.I * (k j : ℂ) * ↑((sites b : ℝ)⁻¹) / (↑(1 : ℝ) : ℂ) =
      Complex.I * ↑(2 * (π * k j / sites b)) := by
    push_cast
    simp only [div_eq_mul_inv]
    ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one, mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0),
    Real.norm_eq_abs, sq_abs]
  unfold symbol
  ring

lemma symbol_le (b : ℕ) (k : ℤ) : symbol b k ≤ (2 * π * k) ^ 2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := π * k / sites b)) 2
  rw [sq_abs, sq_abs] at h
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4 * (sites b : ℝ) ^ 2)).trans_eq ?_
  have hp := sites_pos b
  field_simp
  ring

lemma symbol_lower {k : ℤ} (hk : k ∈ Icc (-(b : ℤ)) b) :
    (2 * π * k) ^ 2 ≤ 4 * symbol b k := by
  have h := odd_energy_lower b hk
  change 16 * (k : ℝ) ^ 2 ≤ symbol b k at h
  rw [mul_pow]
  have hh : (2 * π) ^ 2 ≤ 64 := by nlinarith [Real.pi_le_four, Real.pi_pos]
  exact (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans (by linarith)

/-- N-particle symbol in the centered box. -/
def kineticSymbol (b : ℕ) (k : Fin N → ℤ) := ∑ j, symbol b (k j)

lemma symbol_pos (b : ℕ) (k : Fin N → ℤ) : 0 ≤ kineticSymbol b k :=
  sum_nonneg fun _ _ ↦ by unfold symbol; positivity

lemma symbol_upper (b : ℕ) (k : Fin N → ℤ) : kineticSymbol b k ≤ kSq k := by
  rw [kSq, mul_sum]
  exact sum_le_sum fun j _ ↦ (symbol_le b _).trans_eq (mul_pow _ _ _)

lemma coercive {k : Fin N → ℤ} (hk : k ∈ modes N b) :
    kSq k ≤ 4 * kineticSymbol b k := by
  rw [kSq, kineticSymbol, mul_sum, mul_sum]
  exact sum_le_sum fun j _ ↦ (mul_pow _ _ _).symm.trans_le
    (symbol_lower (Fintype.mem_piFinset.mp hk j))

lemma symbol_limit (k : Fin N → ℤ) :
    Tendsto (fun b ↦ kineticSymbol b k) atTop (𝓝 (kSq k)) := by
  rw [kSq, mul_sum]
  exact tendsto_finsetSum univ fun j _ ↦ by
    rw [← mul_pow]
    exact (tendsto_discreteKineticEnergy (k j)).comp sites_tendsto

/-- Kinetic quadratic form on one spin component. -/
def kinetic (b : ℕ) (u : TorusL2 (Fin N)) :=
  ∑ k ∈ modes N b, kineticSymbol b k * ‖mFourierCoeff u k‖ ^ 2

theorem differences (b : ℕ) (u : TorusL2 (Fin N)) : kinetic b u =
    ∑ j, (sites b : ℝ) ^ 2 * ‖shift b j (sample b u) - sample b u‖ ^ 2 := by
  simp only [kinetic, kineticSymbol, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  have he : shift b j (sample b u) - sample b u = ∑ k ∈ modes N b,
      (mFourierCoeff u k * (mFourier k (step b j) - 1)) • mode b k := by
    simp only [sample, map_sum, map_smul, eigen, ← sum_sub_distrib, smul_smul,
      mul_sub, mul_one, sub_smul]
  rw [he, parseval, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [norm_mul, mul_pow, ← symbol_phase]
  ring


end
end DFT.Continuum.Torus.Grid
