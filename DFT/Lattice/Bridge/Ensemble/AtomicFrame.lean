/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Ensemble.Separated
import DFT.Lattice.Bridge.Ensemble.Rotation

/-!
# Realizing the separated ensemble search

In the centre one mixes the two ionic configurations. On a wing
one mixes the covalent state with the more populated ionic state.
The less populated ionic configuration then has probability q.

## Main results

* `Dimer.populations` gives the two ionic populations on each piece.
* `Dimer.core_members` resolves the individual densities on the plateau.
-/

namespace DFT.Lattice.Bridge.Ensemble
namespace Dimer

noncomputable section
open Real Matrix QM.Finite QM.Finite.Ensemble DFT.Lattice.Bridge.HubbardDimer.Response

inductive Piece
  | core | left | right

open Piece

def columns (s : Piece) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let a := √t
  let b := √(1-t)
  match s with
  | core => !![0,1,0; a,0,b; b,0,-a]
  | left => !![a,b,0; b,-a,0; 0,0,1]
  | right => !![0,b,a; 0,-a,b; 1,0,0]

def member (s : Piece) (t : ℝ) (i : Fin 3) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 (fun j => (columns s t i j : ℂ))

variable {t p q : ℝ}

private lemma orthogonal (s : Piece) (h : t ∈ Set.Icc (0 : ℝ) 1) :
    Orthonormal ℂ (member s t) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  have hr : ∑ k, columns s t j k * columns s t i k = if i = j then 1 else 0 := by
    cases s <;> fin_cases i <;> fin_cases j <;>
      norm_num [columns, Fin.sum_univ_three, mul_self_sqrt h.1, mul_self_sqrt (sub_nonneg.mpr h.2)]
        <;> ring
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [member, WithLp.ofLp_toLp, dotProduct, Pi.star_apply, Complex.star_def,
    Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum, hr]
  split <;> simp

def mixFrame (s : Piece) (h : t ∈ Set.Icc (0 : ℝ) 1) : Frame :=
  OrthonormalBasis.mk (orthogonal s h)
    ((orthogonal s h).linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge

lemma mixFrame_eq (s : Piece) (h : t ∈ Set.Icc (0 : ℝ) 1) (i j : Fin 3) :
    mixFrame s h i j = (columns s t i j : ℂ) := by
  simp [mixFrame, member]

def memberX (φ : Frame) (i : Fin 3) := Complex.normSq (φ i 0) - Complex.normSq (φ i 2)

theorem core_members (h : t ∈ Set.Icc (0 : ℝ) 1) :
    memberX (mixFrame core h) = ![0, 2*t-1, 1-2*t] := by
  funext i
  fin_cases i <;> simp [memberX, mixFrame_eq, columns, Complex.normSq_ofReal,
    mul_self_sqrt h.1, mul_self_sqrt (sub_nonneg.mpr h.2)] <;> ring

def ionic (p q : ℝ) (s : Piece) (t : ℝ) : ℝ × ℝ :=
  match s with
  | core => (q+(p-q)*t,p-(p-q)*t)
  | left => (p+spread p q*t,q)
  | right => (q,p+spread p q*t)

theorem populations (h : Allowed p q) (s : Piece) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (pop (weights h) (mixFrame s ht) 0, pop (weights h) (mixFrame s ht) 2) = ionic p q s t := by
  cases s <;> ext <;>
    simp [pop_eq, Fin.sum_univ_three, weights, mixFrame_eq, columns, Complex.normSq_ofReal,
      mul_self_sqrt ht.1, mul_self_sqrt (sub_nonneg.mpr ht.2), ionic, spread] <;> ring

end
end Dimer

end DFT.Lattice.Bridge.Ensemble
