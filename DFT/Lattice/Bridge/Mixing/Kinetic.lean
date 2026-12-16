/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Mixing.Inverse

/-!
# Kinetic constrained search and the restricted Hartree energy

The positive square roots of the two populations give a
minimizer even when one site is empty. The same probabilities
for the opposite spin determine the double occupation.

## Main results

* `kinetic_min` gives the exact fixed-imbalance kinetic energy.
* `restricted_min` shows that the symmetric variational solution
  remains unique for all repulsive couplings.
-/

namespace DFT.Lattice.Bridge.Mixing

noncomputable section
open Real Filter Topology Propagator

variable {t K b a v x y : ℝ} {p : ℝ → ℝ}
open scoped ComplexConjugate

def kinetic (t x : ℝ) := -t * √(1 - x ^ 2)
def hop (t : ℝ) (u v : ℂ) := -2 * t * (conj u * v).re
def restricted (t K x : ℝ) := 2 * kinetic t x + K * (1 + x ^ 2)

def State (x : ℝ) (u w : ℂ) : Prop :=
  ‖u‖ ^ 2 + ‖w‖ ^ 2 = 1 ∧ ‖u‖ ^ 2 - ‖w‖ ^ 2 = x

lemma root_product {u w : ℂ} (hs : State x u w) :
    √(1 - x ^ 2) = 2 * ‖u‖ * ‖w‖ := by
  obtain ⟨hn,rfl⟩ := hs
  have he : 1 - (‖u‖ ^ 2 - ‖w‖ ^ 2) ^ 2 = (2 * ‖u‖ * ‖w‖) ^ 2 := by
    linear_combination -(1 + ‖u‖ ^ 2 + ‖w‖ ^ 2) * hn
  rw [he,Real.sqrt_sq (by positivity)]

lemma onsite {u w : ℂ} (hs : State x u w) (K : ℝ) :
    2 * K * ((‖u‖ ^ 2) ^ 2 + (‖w‖ ^ 2) ^ 2) = K * (1 + x ^ 2) := by
  obtain ⟨hn,rfl⟩ := hs
  linear_combination K * (1 + ‖u‖ ^ 2 + ‖w‖ ^ 2) * hn

theorem kinetic_min (ht : 0 ≤ t) (hx : |x| ≤ 1) :
    IsLeast {E | ∃ u w, State x u w ∧ hop t u w = E} (kinetic t x) := by
  constructor
  · obtain ⟨hl,hr⟩ := abs_le.mp hx
    let u := √((1 + x) / 2)
    let w := √((1 - x) / 2)
    have hu : 0 ≤ u := Real.sqrt_nonneg _
    have hw : 0 ≤ w := Real.sqrt_nonneg _
    have hs : State x u w := by
      unfold State
      rw [Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hu,Real.norm_of_nonneg hw]
      unfold u w
      rw [Real.sq_sqrt (by linarith),Real.sq_sqrt (by linarith)]
      constructor <;> ring
    refine ⟨u,w,hs,?_⟩
    rw [hop,kinetic,root_product hs,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg hu,Real.norm_of_nonneg hw,Complex.conj_ofReal,← Complex.ofReal_mul,
      Complex.ofReal_re]
    ring
  rintro E ⟨u,w,hs,rfl⟩
  have hh := Complex.re_le_norm (conj u * w)
  rw [norm_mul,Complex.norm_conj] at hh
  rw [kinetic,root_product hs,hop]
  nlinarith [mul_le_mul_of_nonneg_left hh ht]

lemma even_energy (t K x : ℝ) : restricted t K (-x) = restricted t K x := by
  simp [restricted,kinetic]

theorem restricted_min (ht : 0 < t) (hk : 0 < K) (hx : x ≠ 0) :
    restricted t K 0 < restricted t K x := by
  have hh : √(1 - x ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  simp only [restricted,kinetic,zero_pow (by decide : 2 ≠ 0),sub_zero,Real.sqrt_one]
  nlinarith [mul_pos hk (sq_pos_of_ne_zero hx)]

end

end DFT.Lattice.Bridge.Mixing
