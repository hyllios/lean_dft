/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Fragment and environment of a Slater projector

Keep the three independent blocks. The occupied projector may be
specified on any finite direct sum. The fragment spectrum controls
the Gram matrix of the coupling into the environment.

## Main results

* `Cut.ofProjector` extracts the independent blocks.
* `Cut.gram` diagonalizes the Gram matrix of the environment partners.
-/

namespace QM.Finite.Embedding

noncomputable section
open Matrix Real

variable {F E : Type*} [Fintype F] [Fintype E]

structure Cut (F E : Type*) [Fintype F] [Fintype E] where
  frag : Matrix F F ℂ
  link : Matrix E F ℂ
  env : Matrix E E ℂ
  hf : frag.IsHermitian
  he : env.IsHermitian
  ff : frag*frag + linkᴴ*link = frag
  ef : link*frag + env*link = link
  ee : link*linkᴴ + env*env = env

namespace Cut

omit [Fintype F] [Fintype E] in
lemma cross_block {P : Matrix (F ⊕ E) (F ⊕ E) ℂ} (hh : P.IsHermitian) :
    P.toBlocks₂₁ᴴ = P.toBlocks₁₂ := by
  ext i j
  exact congrFun (congrFun hh.eq (.inl i)) (.inr j)

def ofProjector (P : Matrix (F ⊕ E) (F ⊕ E) ℂ) (hh : P.IsHermitian) (hp : P*P = P) :
    Cut F E where
  frag := P.toBlocks₁₁
  link := P.toBlocks₂₁
  env := P.toBlocks₂₂
  hf := funext fun i => funext fun j => congrFun (congrFun hh.eq (.inl i)) (.inl j)
  he := funext fun i => funext fun j => congrFun (congrFun hh.eq (.inr i)) (.inr j)
  ff := by
    rw [cross_block hh]
    ext i j
    have h := congrFun (congrFun hp (.inl i)) (.inl j)
    simp only [Matrix.mul_apply,Fintype.sum_sum_type] at h
    simpa [Matrix.mul_apply,toBlocks₁₁,toBlocks₂₁,toBlocks₁₂] using h
  ef := by
    ext i j
    have h := congrFun (congrFun hp (.inr i)) (.inl j)
    simpa [Matrix.mul_apply,Fintype.sum_sum_type,toBlocks₁₁,toBlocks₂₁,toBlocks₂₂] using h
  ee := by
    rw [cross_block hh]
    ext i j
    have h := congrFun (congrFun hp (.inr i)) (.inr j)
    simp only [Matrix.mul_apply,Fintype.sum_sum_type] at h
    simpa [Matrix.mul_apply,toBlocks₂₁,toBlocks₂₂,toBlocks₁₂] using h

variable [DecidableEq F] (P : Cut F E)

def occ : F → ℝ := P.hf.eigenvalues
def modes : Matrix F F ℂ := P.hf.eigenvectorUnitary.val
def partners := P.link * P.modes

def diag (f : F → ℝ) : Matrix F F ℂ := diagonal (fun i => (f i : ℂ))

lemma orth : P.modesᴴ * P.modes = 1 := P.hf.eigenvectorUnitary.2.1
lemma complete : P.modes * P.modesᴴ = 1 := P.hf.eigenvectorUnitary.2.2

lemma spectral : P.frag = P.modes * diag P.occ * P.modesᴴ := P.hf.spectral_theorem

lemma eigen : P.frag * P.modes = P.modes * diag P.occ := by
  rw [P.spectral,Matrix.mul_assoc,Matrix.mul_assoc,P.orth,mul_one]

lemma gram : P.partnersᴴ * P.partners = diag (fun i => P.occ i*(1-P.occ i)) := by
  have hh : P.linkᴴ*P.link = P.frag - P.frag*P.frag := eq_sub_of_add_eq' P.ff
  rw [partners,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc P.linkᴴ,hh,
    sub_mul,Matrix.mul_assoc P.frag,P.eigen,← Matrix.mul_assoc P.frag,P.eigen,
    mul_sub,← Matrix.mul_assoc,P.orth,one_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,
    P.orth,one_mul]
  ext i j
  by_cases h : i = j <;> simp [diag,diagonal_mul_diagonal,h]
  ring

end Cut

end

end QM.Finite.Embedding
