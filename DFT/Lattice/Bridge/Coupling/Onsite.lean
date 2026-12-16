/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Fractional.Atom
import DFT.Lattice.KohnSham.SpinScaling

/-!
# Onsite exchange including a noncollinear spin density

For two spin modes of the same site, the Wick contraction gives
the determinant of their local spin matrix. This separates the
classical self-energy and its exchange cancellation.

## Main results

* `onsite` gives the exchange formula from the Fock-space pair moment.
* `spinor` checks pointwise cancellation for a single occupied spinor.
* `scaling` and `atomic_error` test the collinear approximation.
-/

namespace DFT.Lattice.Bridge.Coupling

noncomputable section
open Matrix QM.ManyBody

variable {M : ℕ} {U a b : ℝ} {G : Matrix (Fin M) (Fin M) ℂ}

abbrev Block := Matrix (Fin 2) (Fin 2) ℂ

def classicalPart (U n : ℝ) := U / 2 * n ^ 2
def exchange (U : ℝ) (A : Block) := -U / 2 * (A * A).trace.re

def block (G : Matrix (Fin M) (Fin M) ℂ) (i j : Fin M) : Block :=
  !![G i i,G i j;G j i,G j j]

theorem onsite (U : ℝ) (hG : G.IsHermitian) {i j : Fin M} (h : i ≠ j) :
    U * (quasiFree hG * (num i * num j)).trace.re =
      classicalPart U ((G i i).re + (G j j).re) + exchange U (block G i j) := by
  rw [trace_quasiFree_num_mul,ite_eq_right h]
  have hi : (G i i).im = 0 := by
    have hh := congrArg Complex.im (hG.coe_re_apply_self i)
    simpa using hh.symm
  have hj : (G j j).im = 0 := by
    have hh := congrArg Complex.im (hG.coe_re_apply_self j)
    simpa using hh.symm
  simp [classicalPart,exchange,block,trace,diag,Fin.sum_univ_two,Complex.mul_re,hi,hj]
  ring

theorem spinor (U : ℝ) (ψ : Fin 2 → ℂ) :
    classicalPart U (‖ψ 0‖ ^ 2 + ‖ψ 1‖ ^ 2) + exchange U (vecMulVec ψ (star ψ)) = 0 := by
  simp [exchange,classicalPart,trace,diag,Matrix.mul_apply,Fin.sum_univ_two,vecMulVec_apply,
    Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

def collinear (a b : ℝ) : Block := diagonal ![(a : ℂ),(b : ℂ)]
def unpolarized (U n : ℝ) := exchange U (collinear (n/2) (n/2))

lemma diagonal_exchange (U a b : ℝ) :
    exchange U (collinear a b) = -U / 2 * (a ^ 2 + b ^ 2) := by
  simp [exchange,collinear,trace,diag,Matrix.mul_apply,Fin.sum_univ_two,sq]

theorem scaling (U a b : ℝ) :
    exchange U (collinear a b) = (unpolarized U (2*a) + unpolarized U (2*b)) / 2 ∧
    classicalPart U (a+b) + exchange U (collinear a b) = U * (a*b) := by
  simp only [unpolarized,diagonal_exchange,classicalPart]
  constructor <;> ring

theorem atomic_error (hu : 0 ≤ U) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    let E := classicalPart U (a+b) + exchange U (collinear a b)
    IsLeast (Fractional.atomicCosts U a b) (E - U * min (a*b) ((1-a)*(1-b))) := by
  have he := Fractional.atom_repulsive hu ha hb
  dsimp only
  rw [(scaling U a b).2]
  convert he using 1
  unfold Fractional.least
  rcases le_total (a+b) 1 with h|h
  · rw [max_eq_right (by linarith : a+b-1 ≤ 0),min_eq_left (by nlinarith : a*b ≤ (1-a)*(1-b))]
    ring
  rw [max_eq_left (by linarith : 0 ≤ a+b-1),min_eq_right (by nlinarith : (1-a)*(1-b) ≤ a*b)]
  ring

end

end DFT.Lattice.Bridge.Coupling
