/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Embedding.Chain
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Fragment observables of a four-site chain

The left two sites retain exactly one hopping ratio. The coupling
to the other two sites is a scaled real orthogonal matrix. It can
be arbitrarily small and still have rank two.

## Main results

* `fragment_iff` characterizes all full fragment matches.
* `bath_rank` counts the environment partners through disconnection.
-/

namespace DFT.Lattice.Bridge.Embedding

noncomputable section
open Matrix Real QM.Finite
open scoped InnerProductSpace
open scoped ComplexOrder

def fragment (a b c : ℝ) :=
  (occupied a b c).submatrix ![0,1] ![0,1]

def coupling (a b c : ℝ) :=
  (occupied a b c).submatrix ![2,3] ![0,1]

variable {a b c d e f : ℝ} (ha : 0 < a) (hc : 0 < c)
include ha hc

theorem block (b : ℝ) :
    fragment a b c = !![(1/2 : ℂ),↑(cosine a b c)/2; ↑(cosine a b c)/2,1/2] := by
  rw [fragment,filled ha hc]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [signMatrix] <;> ring

lemma angle (b : ℝ) : cosine a b c = (√(1+(b/(a+c))^2))⁻¹ := by
  have he : 1+(b/(a+c))^2 = ((a+c)^2+b^2)/(a+c)^2 := by field_simp
  rw [he,Real.sqrt_div (by positivity),Real.sqrt_sq (by positivity),inv_div]
  rfl

theorem fragment_iff (hb : 0 ≤ b) (hd : 0 < d) (he : 0 ≤ e) (hf : 0 < f) :
    fragment a b c = fragment d e f ↔ b/(a+c) = e/(d+f) := by
  rw [block ha hc,block hd hf,angle ha hc,angle hd hf]
  constructor
  · intro hm
    have hh := congrArg (fun A => A 0 1) hm
    have hr : √(1+(b/(a+c))^2) = √(1+(e/(d+f))^2) := by simpa using hh
    have hs := congrArg (fun x => x^2) hr
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)] at hs
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp (by linarith)
  · intro hh
    rw [hh]

theorem coupling_gram (b : ℝ) :
    (coupling a b c)ᴴ * coupling a b c =
      ((sine a b c : ℂ)/2)^2 • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [coupling,filled ha hc]
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply,Matrix.submatrix_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [signMatrix,Matrix.one_apply,Fin.sum_univ_succ] <;> ring

theorem bath_rank (b : ℝ) :
    (coupling a b c).rank = if b = 0 then 0 else 2 := by
  rw [← rank_conjTranspose_mul_self,coupling_gram ha hc]
  split_ifs with h
  · simp [sine,h]
  · have hh : sine a b c ≠ 0 := div_ne_zero h (scale_pos ha hc b).ne'
    have hn : ((sine a b c : ℂ)/2)^2 ≠ 0 := by simp [hh]
    rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hn),rank_one]
    rfl

end

end DFT.Lattice.Bridge.Embedding
