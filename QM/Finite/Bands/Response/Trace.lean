/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Bands.Response.Derivative

/-!
# Static trace pairing for a density modulation

Use the analytic directional derivative on a complex
Fourier component and pair it with the conjugate mode.

## Main results

* `trace_derivative` identifies the static response including all form factors.
-/

namespace QM.Finite.Bands.Response

noncomputable section
open Matrix Real QM.Finite
open scoped Matrix.Norms.L2Operator

variable {β x y : ℝ}

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def intensity (β : ℝ) (E : ι → ℝ) (V : Matrix ι ι ℂ) :=
  ∑ i, ∑ j, weight β (E i) (E j) * ‖V i j‖^2

theorem trace_derivative (β : ℝ) (E : ι → ℝ) (V : Matrix ι ι ℂ) :
    HasDerivAt (fun z => trace (occupations β E V z * Vᴴ)) (-(intensity β E V : ℂ)) 0 := by
  simp only [trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,intensity,
    Complex.ofReal_sum,← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  convert (matrix_derivative β E V i j).mul_const (star (V i j)) using 1
  rw [mul_assoc,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.ofReal_mul,neg_mul]

end

end QM.Finite.Bands.Response
