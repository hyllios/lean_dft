/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Onsite.Weight

/-!
# Local coefficients of the weighted doubled generator

The choice of weight removes both intersite pair entries while
normalizing the hopping. The two remaining pair fields agree.

## Main results

* `weighted_blocks` computes all four blocks.
* `weight_commutes` verifies that the weight preserves the filled subspace.
-/

namespace DFT.Lattice.Bridge.Onsite

noncomputable section
open Matrix QM.ManyBody
open scoped ComplexOrder

def vA := -2895 * bridge / 17
def vB := -7230 * bridge / 17
def source := -7800 * bridge / 17

def kinetic := normal vA vB (-1)
def gap := anomalous source source 0
def target : Doubled := fromBlocks kinetic gapᴴ gap (-kinetic)
def fit := nambuMatrix γFit αFit

private lemma normal_block : (1 - (2 : ℂ) • γFit) * halfWeight = kinetic := by
  have hk : (bridge : ℂ)^2 = 1/(225*34) := by
    rw [← Complex.ofReal_pow, bridge_sq]; norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.sub_mul, Matrix.smul_mul, γFit, halfWeight, kinetic, vA, vB,
      normal, Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring_nf <;> rw [hk] <;> norm_num

private lemma pair_block : -((2 : ℂ) • αFit) * halfWeight = gap := by
  have hk : (bridge : ℂ)^2 = 1/(225*34) := by
    rw [← Complex.ofReal_pow, bridge_sq]; norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.neg_mul, Matrix.smul_mul, αFit, halfWeight, gap, source,
      anomalous, normal, Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring_nf <;> rw [hk] <;> norm_num

theorem weighted_blocks : (1 - (2 : ℂ) • fit) * weight = target := by
  have ht : γFitᵀ = γFit := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have ha : αFitᴴ = -αFit := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [αFit, anomalous]
  have hg : gapᴴ = -gap := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gap, anomalous]
  have hb : (1 : Mat) - (2 : ℂ) • (1 - γFit) = -(1 - (2 : ℂ) • γFit) := by
    rw [two_smul, two_smul]; abel
  rw [← fromBlocks_one, fit, nambuMatrix, ht, ha, sub_eq_add_neg, fromBlocks_smul,
    fromBlocks_neg, fromBlocks_add, weight, fromBlocks_multiply, target, hg]
  simp only [← sub_eq_add_neg, zero_sub, smul_neg, neg_neg, Matrix.mul_zero,
    add_zero, zero_add, hb, normal_block, Matrix.neg_mul]
  have he := pair_block
  rw [Matrix.neg_mul] at he
  simp [← he]

theorem weight_commutes : weight * fit = fit * weight := by
  have ht : targetᴴ = target := by
    have hh : kineticᴴ = kinetic := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [kinetic, normal]
    simp [target, fromBlocks_conjTranspose, hh]
  have hf : fitᴴ = fit := completion.1.selfadjoint.eq
  rw [← weighted_blocks, conjTranspose_mul, weight_pos.isHermitian.eq, conjTranspose_sub,
    conjTranspose_one, conjTranspose_smul, hf, star_ofNat, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul] at ht
  exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) (sub_right_inj.mp ht)

end

end DFT.Lattice.Bridge.Onsite
