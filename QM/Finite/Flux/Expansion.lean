/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Flux.Mode

/-!
# Variational proof from the discrete Fourier expansion

Expand the second argument of the shifted quadratic form.
Each mode then pairs with the conjugate Fourier coefficient.

## Main results

* `decompose` expands an arbitrary lattice orbital.
* `energy_sum` writes its shifted energy as a sum of real terms.
-/

namespace QM.Finite.Flux

noncomputable section
open Matrix Real
open scoped ComplexConjugate

namespace Uniform

variable {L : ℕ} [NeZero L] {Φ t : ℝ}

def shifted (L : ℕ) [NeZero L] (t Φ e : ℝ) : (ZMod L → ℂ) →ₗ[ℂ] (ZMod L → ℂ) where
  toFun v := act t Φ v - (e : ℂ) • v
  map_add' v w := by ext x; simp [act]; ring
  map_smul' z v := by ext x; simp [act]; ring

def excess (t Φ e : ℝ) (v : ZMod L → ℂ) :=
  (star v ⬝ᵥ (act t Φ v - (e : ℂ) • v)).re

lemma shifted_mode (t Φ e : ℝ) (k : ZMod L) :
    shifted L t Φ e (mode k) = (↑(level t Φ k - e) : ℂ) • mode k := by
  simp [shifted, eigen, sub_smul]

theorem decompose (v : ZMod L → ℂ) :
    v = ∑ k, ((L : ℂ)⁻¹ * ZMod.dft v k) • mode k := by
  ext x
  have he := ZMod.invDFT_apply (ZMod.dft v) x
  rw [LinearEquiv.symm_apply_apply] at he
  rw [he, Finset.sum_apply]
  simp only [smul_eq_mul, Finset.mul_sum, Pi.smul_apply, mode]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_comm k x]; ring

lemma pair (v : ZMod L → ℂ) (k : ZMod L) :
    star v ⬝ᵥ mode k = conj (ZMod.dft v k) := by
  simp only [dotProduct, Pi.star_apply, mode, ZMod.dft_apply, smul_eq_mul, map_sum,
    map_mul, neg_char, star_star, starRingEnd_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

lemma term (v : ZMod L → ℂ) (t Φ e : ℝ) (k : ZMod L) :
    (star v ⬝ᵥ shifted L t Φ e (((L : ℂ)⁻¹ * ZMod.dft v k) • mode k)).re =
      (L : ℝ)⁻¹ * ‖ZMod.dft v k‖ ^ 2 * (level t Φ k - e) := by
  rw [map_smul, shifted_mode, dotProduct_smul, dotProduct_smul, pair, smul_eq_mul, smul_eq_mul]
  have he : (L : ℂ)⁻¹ * ZMod.dft v k * (Complex.ofReal (level t Φ k - e) * conj (ZMod.dft v k)) =
      Complex.ofReal ((L : ℝ)⁻¹ * ‖ZMod.dft v k‖ ^ 2 * (level t Φ k - e)) := by
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
      ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    ring
  rw [he, Complex.ofReal_re]

theorem energy_sum (v : ZMod L → ℂ) (t Φ e : ℝ) :
    excess t Φ e v =
      ∑ k, (L : ℝ)⁻¹ * ‖ZMod.dft v k‖ ^ 2 * (level t Φ k - e) := by
  change (star v ⬝ᵥ shifted L t Φ e v).re = _
  conv_lhs => arg 1; rhs; rw [decompose v]
  rw [map_sum, dotProduct_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun k _ => term v t Φ e k

end Uniform

end

end QM.Finite.Flux
