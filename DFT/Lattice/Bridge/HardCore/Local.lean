/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.HardCore.Search
import Mathlib.Analysis.Matrix.Order

/-!
# The one-site density matrix

A two-by-two Hermitian matrix of trace one is positive exactly when
its determinant is nonnegative. For sufficiency use the quadratic
identity expressing it as its own square plus a scalar matrix.

## Main results

* `local_iff` characterizes all one-site data.
* `site_trace` verifies normalization.
-/

namespace DFT.Lattice.Bridge.HardCore

noncomputable section
open Matrix ComplexConjugate
open scoped ComplexOrder

abbrev Local := Matrix (Fin 2) (Fin 2) ℂ

def site (m : ℝ) (z : ℂ) : Local := !![1-m,conj z; z,m]

def Allowed (m : ℝ) (z : ℂ) : Prop :=
  0 ≤ m ∧ m ≤ 1 ∧ ‖z‖^2 ≤ m*(1-m)

lemma site_trace (m : ℝ) (z : ℂ) : (site m z).trace = 1 := by
  simp [trace, Matrix.diag, Fin.sum_univ_two, site]

lemma site_herm (m : ℝ) (z : ℂ) : (site m z).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [site]

lemma site_det (m : ℝ) (z : ℂ) :
    (site m z).det = ((m*(1-m)-‖z‖^2 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two, ← Complex.normSq_eq_norm_sq]
  simp [site, Complex.normSq_eq_conj_mul_self, mul_comm]

lemma site_sq (m : ℝ) (z : ℂ) :
    site m z = (site m z)ᴴ * site m z + (site m z).det • (1 : Local) := by
  rw [(site_herm m z).eq, Matrix.det_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [site] <;> ring

theorem local_iff (m : ℝ) (z : ℂ) : (site m z).PosSemidef ↔ Allowed m z := by
  have he : 0 ≤ (site m z).det ↔ ‖z‖^2 ≤ m*(1-m) := by
    rw [site_det, Complex.zero_le_real, sub_nonneg]
  constructor
  · intro h
    have hz := he.mp h.det_nonneg
    refine ⟨?_,?_,hz⟩ <;> nlinarith [sq_nonneg ‖z‖]
  · intro h
    have hd := he.mpr h.2.2
    exact (site_sq m z).symm ▸ ((posSemidef_conjTranspose_mul_self (site m z)).add
      (PosSemidef.one.smul hd))

end

end DFT.Lattice.Bridge.HardCore
