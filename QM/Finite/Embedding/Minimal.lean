/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Embedding.Bath

/-!
# Removing pinned fragment indices from the embedding

Index the environment modes by exactly the fractional
occupations. The resulting isometry attains the rank lower
bound, also for the empty bath.

## Main results

* `Cut.isometry` orthonormalizes the reduced bath.
* `Cut.minimal_bath` factors the coupling through this isometry.
-/

namespace QM.Finite.Embedding

noncomputable section
open Matrix Real

variable {F E : Type*} [Fintype F] [Fintype E] [DecidableEq F]

namespace Cut

variable (P : Cut F E)

lemma pinned {i : F} (hi : ¬P.active i) (x : E) : P.bath x i = 0 := by
  have he : P.amplitude i = 0 := not_ne_iff.mp (mt (P.amplitude_ne i).mp hi)
  simp [bath,diag,mul_diagonal,reciprocal,he]

lemma mask_one {i : F} (hi : P.active i) : P.mask i = 1 :=
  ite_eq_right ((P.variance_ne i).mpr hi)

def orbitals : Matrix E {i // P.active i} ℂ := fun x i => P.bath x i.val

theorem isometry : P.orbitalsᴴ * P.orbitals = 1 := by
  ext i j
  change (P.bathᴴ*P.bath) i.val j.val = _
  rw [P.bath_gram,diag,diagonal_apply,Matrix.one_apply,P.mask_one i.property]
  simp [Subtype.val_inj]

open Classical in
theorem minimal_bath :
    ∃ Y : Matrix {i // P.active i} F ℂ, P.link = P.orbitals * Y := by
  refine ⟨fun i x => (diag P.amplitude*P.modesᴴ) i.val x,?_⟩
  rw [P.factorization,Matrix.mul_assoc]
  ext i j
  rw [Matrix.mul_apply,← Fintype.sum_subtype_add_sum_subtype P.active]
  have hz : ∑ k : {i // ¬P.active i},
      P.bath i k.val * (diag P.amplitude * P.modesᴴ) k.val j = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [P.pinned k.property,zero_mul]
  rw [hz,add_zero]
  rfl

lemma support : P.bath * diag P.mask = P.bath := by
  ext x i
  rw [diag,mul_diagonal]
  by_cases hi : P.active i
  · rw [P.mask_one hi,Complex.ofReal_one,mul_one]
  · rw [P.pinned hi,zero_mul]

end Cut

end

end QM.Finite.Embedding
