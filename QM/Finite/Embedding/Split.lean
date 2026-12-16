/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Embedding.Occupied

/-!
# Orthogonal decomposition into the embedded and core projectors

Both projectors act in the original basis. The core is supported
on the environment alone. The result holds without a lower bound
on the nonzero singular values.

## Main results

* `Cut.embedded_projector` proves idempotence of the active density matrix.
* `Cut.decomposition` recovers the original projector as an orthogonal sum.
-/

namespace QM.Finite.Embedding

noncomputable section
open Matrix Real

variable {F E : Type*} [Fintype F] [Fintype E] [DecidableEq F]
open scoped ComplexOrder

namespace Cut

variable (P : Cut F E)

def frozen : Matrix (F ⊕ E) (F ⊕ E) ℂ := fromBlocks 0 0 0 P.core

lemma present_sq : diag P.present * diag P.present = diag P.present := by
  rw [diag_mul]
  congr 1
  funext i
  unfold present
  split <;> simp

lemma filled_support : P.filled * diag P.present = P.filled := by
  rw [← sub_eq_zero,show P.filled*diag P.present-P.filled =
    P.filled*(diag P.present-1) by rw [Matrix.mul_sub,Matrix.mul_one],
    ← conjTranspose_mul_self_mul_eq_zero,P.orbital_gram,Matrix.mul_sub,
    P.present_sq,Matrix.mul_one,sub_self]

theorem embedded_projector :
    P.embedded.IsHermitian ∧ P.embedded * P.embedded = P.embedded := by
  rw [← P.orbital_blocks]
  constructor
  · rw [IsHermitian,conjTranspose_mul,conjTranspose_conjTranspose]
  · rw [← Matrix.mul_assoc,Matrix.mul_assoc P.filled,P.orbital_gram,P.filled_support]

theorem frozen_projector :
    P.frozen.IsHermitian ∧ P.frozen * P.frozen = P.frozen := by
  obtain ⟨hh,hp⟩ := P.core_projector
  simp [frozen,Matrix.IsHermitian,fromBlocks_conjTranspose,hh.eq,fromBlocks_multiply,hp]

theorem decomposition :
    fromBlocks P.frag P.linkᴴ P.link P.env = P.embedded + P.frozen ∧
    P.frozen * P.embedded = 0 := by
  have hh : P.core * P.part = 0 := by
    rw [part,← Matrix.mul_assoc,← Matrix.mul_assoc,P.core_bath,Matrix.zero_mul,
      Matrix.zero_mul]
  constructor
  · rw [embedded,frozen,fromBlocks_add,add_zero,add_zero,add_zero,core,add_sub_cancel]
  · simp [frozen,embedded,fromBlocks_multiply,P.core_link,hh,fromBlocks_zero]

theorem recover_projector (Q : Matrix (F ⊕ E) (F ⊕ E) ℂ) (hh : Q.IsHermitian) (hp : Q * Q = Q) :
    let R := ofProjector Q hh hp
    Q = R.embedded + R.frozen := by
  intro R
  rw [← R.decomposition.1]
  change Q = fromBlocks Q.toBlocks₁₁ Q.toBlocks₂₁ᴴ Q.toBlocks₂₁ Q.toBlocks₂₂
  rw [cross_block hh,fromBlocks_toBlocks]

end Cut

end

end QM.Finite.Embedding
