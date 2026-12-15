/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.PairingCompletion
import QM.ManyBody.Pairing.StrictBounds

/-!
# Generalized density at the hopping optimum

## Main results

* `defect_eq` resolves the defect of the candidate into two spectral subspaces.
* `feasible` verifies both Pauli bounds.
-/

namespace DFT.Lattice.Bridge.PairedSites.Cooling
open Matrix QM.ManyBody Nambu Pairing
open scoped ComplexOrder
noncomputable section

abbrev Block := Matrix (Fin 4) (Fin 4) ℂ
abbrev Doubled := Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ

def normal (q : ℝ) : Block :=
  !![2/3,0,q,0; 0,2/3,0,q; q,0,5/6,0; 0,q,0,5/6]

def pairs : Block := onsite (7/15) (11/30)
def candidate (q : ℝ) : Doubled := nambuMatrix (normal q) pairs

def swapSites : Block := !![0,0,1,0; 0,0,0,1; 1,0,0,0; 0,1,0,0]
def cross : Block := !![0,0,0,-1; 0,0,1,0; 0,1,0,0; -1,0,0,0]
def splitMatrix : Doubled :=
  fromBlocks ((5 : ℂ) • swapSites) cross cross ((5 : ℂ) • swapSites)

structure Root (r q : ℝ) : Prop where
  sq : r ^ 2 = 26
  eq : q ^ 2 + r * q / 10 = 1 / 225
  pos : 0 < r * q

lemma cross_sq : cross * cross = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cross, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]

lemma split_sq : splitMatrix * splitMatrix = (26 : ℂ) • (1 : Doubled) := by
  have ha : swapSites * swapSites = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [swapSites, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]
  have hb : swapSites * cross + cross * swapSites = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [cross, swapSites, Matrix.mul_apply, Fin.sum_univ_four]
  rw [splitMatrix, fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul, ha,
    Matrix.smul_mul, Matrix.mul_smul, ← smul_add _ (swapSites * cross), hb, smul_zero,
    cross_sq, smul_smul]
  have hc : ((5 : ℂ) * 5) • (1 : Block) + 1 = (26 : ℂ) • (1 : Block) := by
    module
  rw [hc, add_comm (1 : Block), hc, ← smul_add, add_comm (cross * _), hb,
    ← fromBlocks_one, fromBlocks_smul, smul_zero, smul_zero]

lemma split_hermitian : splitMatrix.IsHermitian := by
  have ha : swapSitesᴴ = swapSites := by ext i j; fin_cases i <;> fin_cases j <;> simp [swapSites]
  have hb : crossᴴ = cross := by ext i j; fin_cases i <;> fin_cases j <;> simp [cross]
  simp [splitMatrix, IsHermitian, fromBlocks_conjTranspose, ha, hb]

lemma candidate_hermitian (q : ℝ) : (candidate q).IsHermitian := by
  have ha : (normal q)ᴴ = normal q := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [normal]
  have hb : (normal q)ᵀᴴ = (normal q)ᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [normal]
  simp [candidate, nambuMatrix, IsHermitian, fromBlocks_conjTranspose, ha, hb]

lemma candidate_compatible (q : ℝ) : Compatible (candidate q) := by
  have h (i j : Fin 4) : pairs i j + pairs j i = 0 := by
    fin_cases i <;> fin_cases j <;> norm_num [pairs, onsite]
  rintro (i | i) (j | j) <;>
    simp [candidate, nambuMatrix, Matrix.one_apply, h, ← map_add, eq_comm]

lemma normal_transpose (q : ℝ) : (normal q)ᵀ = normal q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [normal]

lemma pairs_adj : pairsᴴ = -pairs := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pairs, onsite]

lemma defect_eq (q : ℝ) :
    candidate q - candidate q * candidate q =
      ((1/225 : ℂ) - (q : ℂ) ^ 2) • (1 : Doubled) - ((q : ℂ)/10) • splitMatrix := by
  have ha : normal q * normal q - pairs * pairs =
      normal q - ((1/225 : ℂ) - (q : ℂ) ^ 2) • (1 : Block) +
        ((q : ℂ)/10) • ((5 : ℂ) • swapSites) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [normal, pairs, onsite, swapSites, Matrix.mul_apply, Fin.sum_univ_four,
        Matrix.one_apply] <;> ring
  have hb : pairs * normal q - normal q * pairs = ((q : ℂ)/10) • cross := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [normal, pairs, onsite, cross, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  rw [candidate, nambuMatrix, normal_transpose, pairs_adj, fromBlocks_multiply,
    splitMatrix, ← fromBlocks_one, fromBlocks_smul, fromBlocks_smul, smul_zero]
  simp only [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, fromBlocks_inj]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (norm := abel) -ha
  · linear_combination (norm := abel) -hb
  · linear_combination (norm := abel) -hb
  · linear_combination (norm := abel) -ha

def weight (r : ℝ) : Doubled := (26 : ℂ) • (1 : Doubled) + (r : ℂ) • splitMatrix

lemma weight_hermitian (r : ℝ) : (weight r).IsHermitian := by
  simp [weight, IsHermitian, split_hermitian.eq]

lemma weight_sq {r : ℝ} (hr : r ^ 2 = 26) : weight r * weight r = (52 : ℂ) • weight r := by
  have he : (r : ℂ) * r = 26 := by exact_mod_cast (pow_two r ▸ hr)
  simp only [weight, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, split_sq]
  rw [smul_add (r : ℂ), smul_smul (r : ℂ) (r : ℂ), he]
  module

lemma weight_pos {r : ℝ} (hr : r ^ 2 = 26) : (weight r).PosSemidef := by
  have h := (posSemidef_conjTranspose_mul_self (weight r)).smul
    (by norm_num : (0 : ℝ) ≤ 1 / 52)
  rw [(weight_hermitian r).eq, weight_sq hr, ← Complex.coe_smul (1 / 52 : ℝ)] at h
  norm_num [smul_smul] at h
  exact h

variable {r q : ℝ}

lemma root_defect (h : Root r q) : candidate q - candidate q * candidate q =
    ((r * q / 260 : ℝ) : ℂ) • weight (-r) := by
  have he : (1/225 : ℂ) - (q : ℂ)^2 = (r : ℂ) * q / 10 := by
    simpa using congrArg Complex.ofReal (show 1/225 - q^2 = r*q/10 by linarith [h.eq])
  have hr : (r : ℂ)^2 = 26 := by exact_mod_cast h.sq
  rw [defect_eq, he, weight]
  push_cast
  rw [smul_add, smul_smul, smul_smul, show (r : ℂ)*q/260*26 = r*q/10 by ring,
    show (r : ℂ)*q/260 * (-r) = -(q : ℂ)/10 by linear_combination -(q : ℂ) / 260 * hr,
    neg_div, neg_smul, sub_eq_add_neg]

lemma feasible (h : Root r q) : (candidate q).PosSemidef ∧ (1 - candidate q).PosSemidef := by
  have hp := weight_pos (r := -r) (by rw [neg_sq, h.sq])
  have hd := hp.smul (div_nonneg h.pos.le (by norm_num : (0 : ℝ) ≤ 260))
  rw [← Complex.coe_smul, ← root_defect h] at hd
  have hq := hd.add (posSemidef_conjTranspose_mul_self (candidate q))
  rw [(candidate_hermitian q).eq, sub_add_cancel] at hq
  rw [complement (candidate_compatible q)]
  exact ⟨hq, hq.transpose.submatrix Sum.swap⟩

end
end DFT.Lattice.Bridge.PairedSites.Cooling
