/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Embedding.Sign

/-!
# Occupied projector of a four-site chain

The negative spectrum depends on all three hoppings, while its
projector at half filling depends only on the middle hopping
relative to the sum of the two outer ones.

## Main results

* `filled` identifies the explicit matrix with the occupied spectral projector.
* `charges` evaluates all four site occupations per spin.
-/

namespace DFT.Lattice.Bridge.Embedding

noncomputable section
open Matrix Real QM.Finite
open scoped InnerProductSpace

abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ

def chain (a b c : ℝ) : Mat :=
  !![0,-a,0,0; -a,0,-b,0; 0,-b,0,-c; 0,0,-c,0]

def scale (a b c : ℝ) := √((a+c)^2+b^2)
def cosine (a b c : ℝ) := (a+c)/scale a b c
def sine (a b c : ℝ) := b/scale a b c

def signMatrix (d e : ℂ) : Mat :=
  !![0,-d,0,e; -d,0,-e,0; 0,-e,0,-d; e,0,-d,0]

def occupied (a b c : ℝ) := specProj (chain a b c) 0

lemma hermitian (a b c : ℝ) : (chain a b c).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [chain]

lemma involution {d e : ℂ} (h : d ^ 2 + e ^ 2 = 1) :
    signMatrix d e * signMatrix d e = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [signMatrix,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply] <;>
    first | ring1 | linear_combination h

lemma polynomial (a b c : ℝ) :
    signMatrix ((a : ℂ)+c) b * chain a b c =
      chain a b c * chain a b c + (↑(a*c) : ℂ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [signMatrix,chain,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply] <;> ring

variable {a b c : ℝ} (ha : 0 < a) (hc : 0 < c)
include ha hc

lemma scale_pos (b : ℝ) : 0 < scale a b c := by unfold scale; positivity

lemma circle (b : ℝ) : cosine a b c ^ 2 + sine a b c ^ 2 = 1 := by
  have hp := scale_pos ha hc b
  rw [cosine,sine,div_pow,div_pow,← add_div,div_eq_iff (by positivity),one_mul,
    scale,Real.sq_sqrt (by positivity)]

lemma normalize_sign (b : ℝ) :
    (scale a b c : ℂ) • signMatrix (cosine a b c) (sine a b c) =
      signMatrix ((a : ℂ)+c) b := by
  have hn : (scale a b c : ℂ) ≠ 0 := by exact_mod_cast (scale_pos ha hc b).ne'
  ext i j
  fin_cases i <;> fin_cases j <;> simp [signMatrix,cosine,sine,mul_div_cancel₀ _ hn,add_comm]

theorem filled (b : ℝ) :
    occupied a b c = (1/2 : ℂ) • (1-signMatrix (cosine a b c) (sine a b c)) := by
  apply negative_projector (hermitian a b c) (involution (by exact_mod_cast circle ha hc b))
    (scale_pos ha hc b) (mul_pos ha hc)
  rw [← Matrix.smul_mul,normalize_sign ha hc b,polynomial]

theorem charges (b : ℝ) (i : Fin 4) : occupied a b c i i = 1/2 := by
  rw [filled ha hc]
  fin_cases i <;> simp [signMatrix]

end

end DFT.Lattice.Bridge.Embedding
