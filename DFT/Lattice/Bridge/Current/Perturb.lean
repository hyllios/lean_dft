/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Current.Response

/-!
# Changing one real bond while preserving the zero mode

The perturbed form loses a multiple of the squared voltage
difference. Completing the square with the static response
locates the exact stability threshold.

## Main results

* `subtract_form` identifies the perturbation.
* `complete` separates a nonnegative form and a scalar remainder.
-/

namespace DFT.Lattice.Bridge.Current

noncomputable section
open Matrix
open scoped ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {p q : V} {K : Matrix V V ℂ} {x : V → ℂ}

def subtractBond (K : Matrix V V ℂ) (p q : V) (c : ℝ) :=
  K - (c : ℂ) • vecMulVec (source p q) (source p q)

omit [Fintype V] in
lemma subtract_hermitian (h : K.IsHermitian) (p q : V) (c : ℝ) :
    (subtractBond K p q c).IsHermitian := by
  apply h.sub
  rw [IsHermitian, conjTranspose_smul, conjTranspose_vecMulVec, source_real]
  simp

lemma subtract_apply (K : Matrix V V ℂ) (p q : V) (c : ℝ) (v : V → ℂ) :
    subtractBond K p q c *ᵥ v = K *ᵥ v - ((c : ℂ) * (v p - v q)) • source p q := by
  rw [subtractBond, sub_mulVec, smul_mulVec, vecMulVec_mulVec, source_left]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, op_smul_eq_mul, smul_eq_mul]
  ring

lemma subtract_zero (h : Valid K) (p q : V) (c : ℝ) :
    subtractBond K p q c *ᵥ 1 = 0 := by
  rw [subtract_apply, h.2.1, Pi.one_apply, Pi.one_apply, sub_self, mul_zero,
    zero_smul, sub_zero]

lemma subtract_form (K : Matrix V V ℂ) (p q : V) (c : ℝ) (v : V → ℂ) :
    form (subtractBond K p q c) v = form K v - c * ‖v p - v q‖ ^ 2 := by
  rw [form, subtract_apply, dotProduct_sub, dotProduct_smul, source_right,
    smul_eq_mul, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_mul, Complex.sub_re, Complex.ofReal_re, form]

lemma complete (h : Valid K) (hp : p ≠ q) (hx : K *ᵥ x = source p q)
    (c : ℝ) (v : V → ℂ) :
    form (subtractBond K p q c) v =
      form K (v - ((c : ℂ) * (v p - v q)) • x) +
        c * (1 - c * form K x) * ‖v p - v q‖ ^ 2 := by
  have he := duality h.1 x v
  rw [hx, source_real, source_left] at he
  have hd := (drop h hp hx).2
  conv_rhs => lhs; rw [form]
  rw [subtract_form, star_sub, star_smul, mulVec_sub, mulVec_smul, hx,
    sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    smul_dotProduct, smul_dotProduct, he, source_right, source_right, hd]
  generalize v p - v q = z
  simp only [smul_eq_mul, ← starRingEnd_apply, map_mul, Complex.conj_ofReal, form,
    Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

end

end DFT.Lattice.Bridge.Current
