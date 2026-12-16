/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Collective.Tower
import DFT.Lattice.Bridge.Collective.Weights
import QM.Finite.KMS

/-!
# Gibbs states in the collective sector

Diagonalize only the selected sector, then lift its density
matrix to Fock space. The expectation of the physical source
is the weighted first moment of its collective levels.

## Main results

* `ensemble_density` verifies positivity and normalization after lifting.
* `readout` identifies the macroscopic observable with the scalar sum.
-/

namespace DFT.Lattice.Bridge.Collective

noncomputable section
open Matrix QM.ManyBody Finset HardCore

variable {L : ℕ}
open Real QM.Finite
open scoped Matrix.Norms.L2Operator ComplexOrder

def ham (L : ℕ) (h : ℝ) : Small L := -(h : ℂ) • levels L

def ensemble (L : ℕ) (β h : ℝ) :=
  modes L * gibbs (ham L h) β * (modes L)ᴴ

lemma ham_herm (L : ℕ) (h : ℝ) : (ham L h).IsHermitian := by
  simp [ham,levels,IsHermitian]
  congr 2

theorem compression (L : ℕ) (h : ℝ) :
    (-(h : ℂ) • etaSource L) * modes L = modes L * ham L h := by
  rw [ham,Matrix.smul_mul,tower_spectrum,Matrix.mul_smul]

theorem ensemble_density (L : ℕ) (β h : ℝ) :
    (ensemble L β h).PosSemidef ∧ (ensemble L β h).trace = 1 := by
  refine ⟨(gibbs_posDef (ham_herm L h) β).posSemidef.mul_mul_conjTranspose_same _,?_⟩
  rw [ensemble,trace_mul_cycle,modes_iso,Matrix.one_mul,trace_gibbs (ham_herm _ _)]

lemma diagonal_weight (L : ℕ) (β h : ℝ) :
    boltzmann (ham L h) β =
      diagonal fun k => ((exp (β*h*L)*weight β h k.val : ℝ) : ℂ) := by
  rw [boltzmann_eq_exp (ham_herm L h),ham,levels,← diagonal_smul,← diagonal_smul,
    Matrix.exp_diagonal]
  congr 1
  funext k
  rw [weight,← exp_add]
  simp [← Complex.exp_eq_exp_ℂ,Complex.ofReal_exp,level]
  congr 1
  ring

lemma partition (L : ℕ) (β h : ℝ) :
    partitionFn (ham L h) β = exp (β*h*L)*Z L β h := by
  simp only [partitionFn,diagonal_weight,trace_diagonal,Complex.re_sum,Complex.ofReal_re]
  rw [Z,mul_sum,Fin.sum_univ_eq_sum_range (fun k => exp (β*h*L)*weight β h k)]

lemma source_trace (L : ℕ) (β h : ℝ) :
    (ensemble L β h * etaSource L).trace = (gibbs (ham L h) β * levels L).trace := by
  rw [trace_mul_comm,ensemble,← Matrix.mul_assoc,← Matrix.mul_assoc,tower_spectrum,
    Matrix.mul_assoc (modes L),trace_mul_cycle,modes_iso,Matrix.one_mul,trace_mul_comm]

theorem readout (hL : 0 < L) (β h : ℝ) :
    (ensemble L β h * etaSource L).trace.re / (2*L) = order L β h := by
  rw [source_trace,gibbs,partition,diagonal_weight,Matrix.smul_mul,trace_smul,
    smul_eq_mul,← Complex.ofReal_inv,Complex.re_ofReal_mul,levels,diagonal_mul_diagonal,
    trace_diagonal,Complex.re_sum]
  have he : (∑ k : Level L, (((exp (β*h*L)*weight β h k.val : ℝ) : ℂ) *
      (level L k.val : ℂ)).re) =
      exp (β*h*L) * (L*Z L β h - 2*moment L β h) := by
    simp only [Complex.re_ofReal_mul, Complex.ofReal_re]
    rw [Fin.sum_univ_eq_sum_range (fun k => exp (β*h*L)*weight β h k * level L k),
      Z,moment,mul_sum,mul_sum,← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro k _
    unfold level
    ring
  rw [he,order]
  have hp := Z_pos L β h
  field_simp

end

end DFT.Lattice.Bridge.Collective
