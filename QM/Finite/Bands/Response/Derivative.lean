/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Bands.Response.Fermi

/-!
# Differentiating a thermal Fermi matrix

The exponential insertion gives the derivative before inversion,
including off-diagonal entries within degenerate eigenspaces.

## Main results

* `matrix_derivative` gives the directional derivative entrywise.
* `shift_response` gives the trace pairing with the reverse shift.
-/

namespace QM.Finite.Bands.Response

noncomputable section
open Matrix Real QM.Finite
open scoped Matrix.Norms.L2Operator

variable {β x y : ℝ}

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def occupations (β : ℝ) (E : ι → ℝ) (V : Matrix ι ι ℂ) (z : ℂ) :=
  Ring.inverse (1 + NormedSpace.exp ((β : ℂ) • (diagonal (fun i => (E i : ℂ)) + z • V)))

def denominator (β : ℝ) (E : ι → ℝ) : (Matrix ι ι ℂ)ˣ where
  val := diagonal fun i => ((1+exp (β*E i) : ℝ) : ℂ)
  inv := diagonal fun i => (fermi β (E i) : ℂ)
  val_inv := by
    rw [diagonal_mul_diagonal,← diagonal_one]
    congr 1
    funext i
    rw [← Complex.ofReal_mul,fermi,mul_inv_cancel₀ (by positivity),Complex.ofReal_one]
  inv_val := by
    rw [diagonal_mul_diagonal,← diagonal_one]
    congr 1
    funext i
    rw [← Complex.ofReal_mul,fermi,inv_mul_cancel₀ (by positivity),Complex.ofReal_one]

theorem matrix_derivative (β : ℝ) (E : ι → ℝ) (V : Matrix ι ι ℂ) (i j : ι) :
    HasDerivAt (fun z => occupations β E V z i j) (-(weight β (E i) (E j) : ℂ) * V i j) 0 := by
  let H := diagonal (fun k => (E k : ℂ))
  let F := fun z : ℂ => 1 + NormedSpace.exp ((β : ℂ) • (H + z • V))
  have hF : HasDerivAt F (-matsubaraInsertion H V 1 (-β)) 0 := by
    simpa only [F,Complex.ofReal_neg,neg_neg] using
      (hasDerivAt_thermalEvolution H V (-β)).const_add 1
  have he : F 0 = ↑(denominator β E) := by
    simp only [F,H,zero_smul,add_zero,← diagonal_smul,Matrix.exp_diagonal]
    change _ = Matrix.diagonal (fun k => ((1+exp (β*E k) : ℝ) : ℂ))
    rw [← diagonal_one,diagonal_add]
    congr 1
    funext k
    simp [← Complex.exp_eq_exp_ℂ,Complex.ofReal_exp]
  have hi := hasFDerivAt_ringInverse (𝕜 := ℂ) (denominator β E)
  rw [← he] at hi
  let L := (entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  have hd := L.hasFDerivAt.comp_hasDerivAt 0 (hi.comp_hasDerivAt 0 hF)
  simp only [neg_apply,ContinuousLinearMap.mulLeftRight_apply,
    Matrix.mul_neg,Matrix.neg_mul,neg_neg] at hd
  let B := diagonal fun k => (fermi β (E k) : ℂ)
  change HasDerivAt (fun z => occupations β E V z i j)
    ((B * matsubaraInsertion H V 1 (-β) * B) i j) 0 at hd
  rw [mul_diagonal,diagonal_mul,matsubaraInsertion_one_diagonal] at hd
  convert hd using 1
  rw [← Complex.ofReal_neg,← insertion]
  push_cast
  ring

def probe (p : Equiv.Perm ι) : Matrix ι ι ℂ := fun i j => if j = p i then 1 else 0

lemma pairing (p : Equiv.Perm ι) (A : Matrix ι ι ℂ) :
    trace (A * (probe p)ᴴ) = ∑ i, A i (p i) := by
  simp [trace,Matrix.mul_apply,probe,apply_ite]

theorem shift_response (β : ℝ) (E : ι → ℝ) (p : Equiv.Perm ι) :
    HasDerivAt (fun z => trace (occupations β E (probe p) z * (probe p)ᴴ))
      (-(↑(∑ i, weight β (E i) (E (p i))) : ℂ)) 0 := by
  simp_rw [pairing,Complex.ofReal_sum,← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum fun i _ => ?_
  simpa [probe] using matrix_derivative β E (probe p) i (p i)

end

end QM.Finite.Bands.Response
