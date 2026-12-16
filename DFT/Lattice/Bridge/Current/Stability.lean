/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Current.Perturb

/-!
# Sharp stability threshold for the real bond reversal

Test the perturbed quadratic form on the response vector.
At threshold the vector becomes a second zero mode. Above
threshold it gives an explicit direction of negative energy.

## Main results

* `stability` decides whether the constant ground mode stays simple.
* `critical` and `unstable` cover equality and loss of positivity.
-/

namespace DFT.Lattice.Bridge.Current

noncomputable section
open Matrix
open scoped ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {p q : V} {K : Matrix V V ℂ} {x : V → ℂ}

variable (h : Valid K) (hp : p ≠ q) (hx : K *ᵥ x = source p q) {c : ℝ}
include h hp hx

lemma response_value (c : ℝ) :
    form (subtractBond K p q c) x = form K x * (1 - c * form K x) := by
  rw [subtract_form, (drop h hp hx).2, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

theorem stability (hc : 0 ≤ c) :
    Valid (subtractBond K p q c) ↔ c * form K x < 1 := by
  constructor
  · intro hs
    have hh := hs.2.2 x (nonconstant h hp hx)
    rw [response_value h hp hx] at hh
    exact sub_pos.mp (pos_of_mul_pos_right hh (drop h hp hx).1.le)
  intro he
  refine ⟨subtract_hermitian h.1 _ _ _, subtract_zero h _ _ _, fun v hv => ?_⟩
  rcases hc.eq_or_lt with rfl|hc
  · simpa [subtractBond] using h.2.2 v hv
  by_cases hv' : v p = v q
  · rw [subtract_form, hv', sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0),
      mul_zero, sub_zero]
    exact h.2.2 v hv
  rw [complete h hp hx]
  exact add_pos_of_nonneg_of_pos (nonnegative h _)
    (mul_pos (mul_pos hc (sub_pos.mpr he)) (sq_pos_of_pos
      (norm_pos_iff.mpr (sub_ne_zero.mpr hv'))))

theorem critical (he : c * form K x = 1) :
    (∀ v, 0 ≤ form (subtractBond K p q c) v) ∧ subtractBond K p q c *ᵥ x = 0 ∧
      ¬ ∃ z, ∀ i, x i = z := by
  refine ⟨fun v => ?_, ?_, nonconstant h hp hx⟩
  · rw [complete h hp hx, he, sub_self, mul_zero, zero_mul, add_zero]
    exact nonnegative h _
  rw [subtract_apply, hx, (drop h hp hx).2, ← Complex.ofReal_mul, he,
    Complex.ofReal_one, one_smul, sub_self]

theorem unstable (he : 1 < c * form K x) :
    form (subtractBond K p q c) x < 0 := by
  rw [response_value h hp hx]
  exact mul_neg_of_pos_of_neg (drop h hp hx).1 (sub_neg.mpr he)

end

end DFT.Lattice.Bridge.Current
