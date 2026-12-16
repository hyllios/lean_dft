/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.HubbardDimerXC

/-!
# Analytic coordinates for the Hubbard dimer density curve

Use the signed ratio r of the imbalance to the scalar root.
At fixed ratio the stationary equation becomes quadratic.

## Main results

* `physical` places the root in its physical interval.
* `kinetic` eliminates the remaining square root.
* `stationary` verifies the exact stationarity equation.
-/

namespace DFT.Lattice.Bridge.DimerLimit

noncomputable section
open Matrix Real Filter Topology HubbardDimer
open DFT.Lattice.HK DFT.Lattice.KohnSham DFT.Lattice.Spin DFT.Lattice.TDDFT QM.Finite

variable {t U x r s z : ℝ}

def gap (t U r : ℝ) := √(U ^ 2 + 16 * t ^ 2 / (1 - r ^ 2))
def den (t U r : ℝ) := gap t U r - U * r ^ 2
def root (t U r : ℝ) := (gap t U r - U) / den t U r
def charge (t U r : ℝ) := r * root t U r
def potential (t U r : ℝ) := -r * (U + gap t U r) / 2
def double (t U r : ℝ) := root t U r * (1 + r ^ 2) / 2

lemma margin (hr : |r| < 1) : 0 < 1 - r ^ 2 :=
  by nlinarith [abs_nonneg r,sq_abs r]

lemma gap_sq (t U : ℝ) (hr : |r| < 1) :
    gap t U r ^ 2 = U ^ 2 + 16 * t ^ 2 / (1 - r ^ 2) := by
  have hh := margin hr
  exact Real.sq_sqrt (by positivity)

lemma identity (t U : ℝ) (hr : |r| < 1) :
    (1 - r ^ 2) * (gap t U r - U) * (gap t U r + U) = 16 * t ^ 2 := by
  rw [mul_assoc,mul_comm (gap t U r - U),← sq_sub_sq,gap_sq t U hr,add_sub_cancel_left,
    mul_div_cancel₀ _ (margin hr).ne']

lemma strict (ht : 0 < t) (U : ℝ) (hr : |r| < 1) : U < gap t U r := by
  have hh := margin hr
  have hp : 0 < 16 * t ^ 2 / (1 - r ^ 2) := by positivity
  exact lt_sqrt_of_sq_lt (by linarith)

lemma den_pos (ht : 0 < t) (hu : 0 ≤ U) (hr : |r| < 1) : 0 < den t U r := by
  unfold den
  linarith [strict ht U hr,mul_nonneg hu (margin hr).le]

lemma range_root (ht : 0 < t) (hu : 0 ≤ U) (hr : |r| < 1) :
    root t U r ∈ Set.Ioc (0 : ℝ) 1 := by
  have hd := den_pos ht hu hr
  rw [root,Set.mem_Ioc,div_le_one hd]
  refine ⟨div_pos (sub_pos.mpr (strict ht _ hr)) hd,?_⟩
  unfold den
  linarith [mul_nonneg hu (margin hr).le]

theorem physical (ht : 0 < t) (hu : 0 ≤ U) (hr : |r| < 1) :
    root t U r ∈ Set.Ioc |charge t U r| 1 := by
  obtain ⟨hp,hq⟩ := range_root ht hu hr
  rw [charge,abs_mul,abs_of_pos hp]
  exact ⟨mul_lt_of_lt_one_left hp hr,hq⟩

theorem kinetic (ht : 0 < t) (hu : 0 ≤ U) (hr : |r| < 1) :
    dimerS (charge t U r) (root t U r) = 4 * t / den t U r := by
  have hd := den_pos ht hu hr
  rw [dimerS,Real.sqrt_eq_iff_eq_sq (dimerS_pos (physical ht hu hr)).le (by positivity),
    charge,root]
  field_simp
  unfold den
  linear_combination identity t U hr

theorem stationary (ht : 0 < t) (hu : 0 ≤ U) (hr : |r| < 1) :
    dimerSlope U (charge t U r) (root t U r) = 2 * t * (1 - root t U r) := by
  have hd := den_pos ht hu hr
  have hz := (range_root ht hu hr).1
  rw [dimerSlope,kinetic ht hu hr,charge,mul_pow,mul_div_cancel_right₀ _ (pow_ne_zero 2 hz.ne'),
    root]
  field_simp
  unfold den
  ring

end

end DFT.Lattice.Bridge.DimerLimit
