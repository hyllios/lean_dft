/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Cooling.Matrix
import QM.ManyBody.PairingResponse

/-!
# A sharp supporting inequality for the dimer

## Main results

* `optimal` proves that every optimal normal completion coincides with the candidate.
-/

namespace DFT.Lattice.Bridge.PairedSites.Cooling
open Matrix QM.ManyBody
open scoped ComplexOrder
noncomputable section

private lemma dual {G X W : Doubled}
    (hg : G.IsHermitian) (hw : W.IsHermitian) (hs : W * W = (52 : ℂ) • W)
    (hz : W * (G - G * G) = 0)
    (hx : X.PosSemidef) (hx' : (1 - X).PosSemidef) :
    let L := W - W * G - G * W
    0 ≤ (L * (X - G)).trace.re ∧ ((L * (X - G)).trace.re = 0 → (X - G) * W = 0) := by
  intro L
  let D := X - G
  have hd : D.IsHermitian := hx.isHermitian.sub hg
  have he : trace (L * D) = trace (W * ((X - X * X) + D * D)) := by
    have h : (X - X * X) + D * D = (G - G * G) + D - G * D - D * G := by
      unfold D
      noncomm_ring
    rw [h, Matrix.mul_sub W, Matrix.mul_sub W, Matrix.mul_add W, hz, zero_add, trace_sub,
      trace_sub, ← Matrix.mul_assoc W D G, trace_mul_cycle W D G, ← Matrix.mul_assoc,
      show L = W - W * G - G * W from rfl, Matrix.sub_mul, Matrix.sub_mul,
      trace_sub, trace_sub]
  have h1 := (defect_nonneg hx hx').conjTranspose_mul_mul_same W
  have h2 := posSemidef_conjTranspose_mul_self (D * W)
  have ht : (Wᴴ * (X - X * X) * W).trace + ((D * W)ᴴ * (D * W)).trace =
      (52 : ℂ) * trace (L * D) := by
    rw [he, conjTranspose_mul, hw.eq, hd.eq, ← Matrix.mul_assoc (W * D), Matrix.mul_assoc W D D,
      ← trace_add, ← Matrix.add_mul, ← Matrix.mul_add, trace_mul_cycle, hs, Matrix.smul_mul,
      trace_smul,
      smul_eq_mul]
  have hn := (Complex.nonneg_iff.mp h1.trace_nonneg).1
  obtain ⟨hm, hz'⟩ := Complex.nonneg_iff.mp h2.trace_nonneg
  have hr := congrArg Complex.re ht
  norm_num [Complex.mul_re, -conjTranspose_mul] at hr
  change 0 ≤ (L * D).trace.re ∧ ((L * D).trace.re = 0 → D * W = 0)
  refine ⟨by linarith, fun h => ?_⟩
  apply trace_conjTranspose_mul_self_eq_zero_iff.mp
  exact Complex.ext (by rw [Complex.zero_re]; linarith) hz'.symm

variable {r q : ℝ}

lemma orthogonal (h : Root r q) :
    weight r * (candidate q - candidate q * candidate q) = 0 := by
  have hw : weight (-r) = (52 : ℂ) • (1 : Doubled) - weight r := by
    unfold weight
    rw [Complex.ofReal_neg, neg_smul]
    module
  rw [root_defect h, Matrix.mul_smul, hw, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.mul_one, weight_sq h.sq, sub_self, smul_zero]

def change (X : Block) : Doubled := fromBlocks X 0 0 (-Xᵀ)

private lemma strict (h : Root r q) {X : Block} (hz : change X * weight r = 0) : X = 0 := by
  have hr : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by nlinarith [h.sq])
  rw [change, weight, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul,
    splitMatrix,
    fromBlocks_multiply, fromBlocks_smul, fromBlocks_smul, fromBlocks_add,
    ← fromBlocks_zero, fromBlocks_inj] at hz
  have he := hz.2.1
  rw [smul_zero, zero_add, Matrix.zero_mul, add_zero] at he
  have ht := (smul_eq_zero.mp he).resolve_left hr
  simpa only [Matrix.mul_assoc, cross_sq, Matrix.mul_one, Matrix.zero_mul] using
    congrArg (fun A => A * cross) ht

private lemma block_trace (A B C D : Block) :
    (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [trace, Fintype.sum_sum_type]

def grad (U V A K : Block) := U - (U * A + V * K) - (A * U + (-K) * V)

private lemma blocks (U V A K X : Block) :
    let W := fromBlocks U V V U
    let G := fromBlocks A (-K) K (1 - A)
    trace ((W - W * G - G * W) * change X) =
      trace (grad U V A K * X) + trace (grad U V A K * Xᵀ) := by
  intro W G
  have he : U - (V * -K + U * (1 - A)) - (K * V + (1 - A) * U) = -(grad U V A K) := by
    unfold grad
    noncomm_ring
  unfold W G change
  rw [fromBlocks_multiply, fromBlocks_multiply, sub_eq_add_neg, sub_eq_add_neg,
    fromBlocks_neg, fromBlocks_neg, fromBlocks_add, fromBlocks_add, fromBlocks_multiply,
    block_trace, Matrix.mul_zero, Matrix.mul_zero, add_zero, zero_add]
  simp only [← sub_eq_add_neg, he]
  rw [Matrix.neg_mul (grad _ _ _ _), Matrix.mul_neg, neg_neg]
  rfl

def slope (r q : ℝ) := 52 * q + 13/5 * r
def kinetic (X : Block) : ℝ := -(X 0 2 + X 1 3 + X 2 0 + X 3 1).re

lemma gradient (r q : ℝ) :
    grad ((26 : ℂ) • (1 : Block) + (r : ℂ) • (5 : ℂ) • swapSites)
      ((r : ℂ) • cross) (normal q) pairs =
    Pairing.siteScalar (-26/3 - 10*r*q) (-52/3 - 10*r*q) - (slope r q : ℂ) • swapSites := by
  ext i j
  simp only [grad, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four,
    Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.one_apply, normal,
      cross, swapSites, pairs, Pairing.onsite, Pairing.siteScalar, diagonal, slope] <;> ring

private lemma direction {X : Block} (ha : X 0 0 + X 1 1 = 0) (hb : X 2 2 + X 3 3 = 0)
    (a b : ℂ) (c : ℝ) :
    trace ((Pairing.siteScalar a b - (c : ℂ) • swapSites) * X) =
      -(c : ℂ) * (X 0 2 + X 1 3 + X 2 0 + X 3 1) := by
  rw [Matrix.sub_mul, Matrix.smul_mul, trace_sub, trace_smul, smul_eq_mul]
  simp only [trace, diag_apply, Fin.sum_univ_four, Pairing.siteScalar,
    Matrix.mul_apply, swapSites]
  simp [diagonal]
  linear_combination a * ha + b * hb

private lemma derivative {X : Block} (ha : X 0 0 + X 1 1 = 0) (hb : X 2 2 + X 3 3 = 0) :
    let W := weight r
    let G := candidate q
    (trace ((W - W * G - G * W) * change X)).re = 2 * slope r q * kinetic X := by
  intro W G
  unfold W G
  rw [weight, splitMatrix, ← fromBlocks_one, fromBlocks_smul, fromBlocks_smul,
    fromBlocks_add, smul_zero, zero_add, candidate, nambuMatrix, normal_transpose,
    pairs_adj, blocks, gradient, direction ha hb, direction (X := Xᵀ) ha hb]
  simp [kinetic, Complex.mul_re]
  ring

lemma kinetic_normal (q : ℝ) : kinetic (normal q) = -4 * q := by
  simp [kinetic, normal]
  ring

lemma optimal (h : Root r q) {X : Block}
    (ha : X 0 0 + X 1 1 = 4 / 3) (hb : X 2 2 + X 3 3 = 5 / 3)
    (hp : (nambuMatrix X pairs).PosSemidef) (hc : (1 - nambuMatrix X pairs).PosSemidef) :
    0 ≤ slope r q * (kinetic X - kinetic (normal q)) ∧
      (slope r q * (kinetic X - kinetic (normal q)) = 0 → X = normal q) := by
  have hd := dual (candidate_hermitian q) (weight_hermitian r) (weight_sq h.sq)
    (orthogonal h) hp hc
  have he : nambuMatrix X pairs - candidate q = change (X - normal q) := by
    simp only [candidate, change, nambuMatrix, sub_eq_add_neg, fromBlocks_neg,
      fromBlocks_add, fromBlocks_inj, transpose_add, transpose_neg]
    exact ⟨trivial, by abel, by abel, by abel⟩
  have h1 : (X - normal q) 0 0 + (X - normal q) 1 1 = 0 := by
    norm_num [normal]
    linear_combination ha
  have h2 : (X - normal q) 2 2 + (X - normal q) 3 3 = 0 := by
    norm_num [normal]
    linear_combination hb
  have hf : kinetic (X - normal q) = kinetic X - kinetic (normal q) := by
    simp only [kinetic, Matrix.sub_apply, Complex.add_re, Complex.sub_re]
    ring
  dsimp only at hd
  rw [he, derivative h1 h2, hf, mul_assoc] at hd
  exact ⟨nonneg_of_mul_nonneg_right hd.1 (by norm_num),
    fun hz => sub_eq_zero.mp (strict h (hd.2 (by rw [hz, mul_zero])))⟩

end
end DFT.Lattice.Bridge.PairedSites.Cooling
