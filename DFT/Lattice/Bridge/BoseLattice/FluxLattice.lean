/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.BoseLattice.OnsiteInverse

/-!
# Four-site magnetic hopping and its critical pair Hamiltonian

## Main results

* `positive` verifies the nonnegative weight at the degeneracy point.
* `fixed_normal` and `fixed_pair` compute the physical fields.
-/

namespace DFT.Lattice.Bridge.BoseLattice.Paired.Flux

open Matrix Matrix.Spectral Complex
open scoped InnerProductSpace ComplexConjugate ComplexOrder
noncomputable section

/-- All bonds are purely imaginary, and the skew matrix squares to minus nine. -/
def B : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, I, 2 * I, 2 * I;
     -I, 0, 2 * I, -2 * I;
     -2 * I, -2 * I, 0, I;
     -2 * I, 2 * I, -I, 0]

def hop := (1 / 4 : ℂ) • B
def weight := 1 + (1 / 3 : ℂ) • B
def ratio (_ : Fin 4) := (1 / 2 : ℝ)
def potential (_ : Fin 4) := (5 / 4 : ℝ)

lemma skew (i j : Fin 4) : B j i = -B i j := by
  fin_cases i <;> fin_cases j <;> norm_num [B]

lemma imaginary (i j : Fin 4) : conj (B i j) = -B i j := by
  fin_cases i <;> fin_cases j <;> norm_num [B, map_ofNat]

lemma herm : B.IsHermitian := by
  ext i j
  rw [conjTranspose_apply, Complex.star_def, imaginary, skew i j, neg_neg]

lemma squared : B * B = (9 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_four, B, Matrix.one_apply, I_mul_I, mul_assoc] <;>
    ring_nf <;> norm_num

lemma hop_hermitian : hop.IsHermitian := by
  ext i j
  simp [hop, imaginary, skew i j]

lemma hop_skew (i j : Fin 4) : hop j i = -hop i j := by
  simp [hop, skew i j]

lemma weight_hermitian : weight.IsHermitian := by
  apply isHermitian_one.add
  ext i j
  simp [imaginary, skew i j]

lemma positive : weight.PosSemidef := by
  have he : weightᴴ * weight = (2 : ℂ) • weight := by
    rw [weight_hermitian.eq]
    unfold weight
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, squared]
    module
  have hh := (posSemidef_conjTranspose_mul_self weight).smul
    (by norm_num [Complex.nonneg_iff, Complex.div_re, Complex.div_im,
      Complex.normSq_apply] : (0 : ℂ) ≤ 1 / 2)
  rw [he, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul] at hh
  exact hh

lemma fixed_normal : normal weight ratio = field hop potential := by
  ext i j
  by_cases h : i = j
  · subst j
    have hh := skew i i
    simp [weight, hop, ratio, potential, field, normal]
    linear_combination (1 / 12 : ℂ) * hh
  · simp [weight, hop, ratio, field, normal, h, Ne.symm h, skew i j]
    ring

lemma fixed_pair : pairing weight ratio = -1 := by
  ext i j
  by_cases h : i = j
  · subst j
    have hh := skew i i
    simp [weight, ratio, pairing]
    linear_combination -(1 / 6 : ℂ) * hh
  · simp [weight, ratio, pairing, h, Ne.symm h, skew i j]

/-- The oriented triangular product has a nonzero imaginary part. -/
theorem triangle : (hop 0 1 * hop 1 2 * hop 2 0).im = 1 / 16 := by
  norm_num [hop, B, Complex.mul_im, Complex.mul_re, Complex.div_re, Complex.div_im,
    Complex.normSq_apply]

end
end DFT.Lattice.Bridge.BoseLattice.Paired.Flux
