/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Embedding.Minimal

/-!
# Frozen occupied orbitals outside the bath

Remove the bath contribution from the environment density matrix.
The remainder is precisely the projector onto the fully occupied
environment orbitals orthogonal to the bath.

## Main results

* `Cut.core_projector` proves Hermiticity and idempotence.
* `Cut.core_bath` and `Cut.core_link` eliminate all couplings.
-/

namespace QM.Finite.Embedding

noncomputable section
open Matrix Real

variable {F E : Type*} [Fintype F] [Fintype E] [DecidableEq F]

namespace Cut

variable (P : Cut F E)

def part := P.bath * diag P.vacancy * P.bathᴴ
def core := P.env - P.part

lemma core_bath : P.core * P.bath = 0 := by
  rw [core,Matrix.sub_mul,P.complementary,part,Matrix.mul_assoc _ P.bathᴴ,
    P.bath_gram,Matrix.mul_assoc,diag_comm,← Matrix.mul_assoc,P.support,sub_self]

lemma core_link : P.core * P.link = 0 := by
  rw [P.factorization,← Matrix.mul_assoc,← Matrix.mul_assoc,P.core_bath,
    Matrix.zero_mul,Matrix.zero_mul]

lemma env_part : P.env * P.part = P.part - P.link * P.linkᴴ := by
  have he : P.link*P.linkᴴ = P.bath * diag P.variance * P.bathᴴ := by
    have hh : P.partners * P.partnersᴴ = P.link*P.linkᴴ := by
      rw [partners,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc P.modes,
        P.complete,Matrix.one_mul]
    rw [← hh,← P.recover,conjTranspose_mul,diag_star,← Matrix.mul_assoc,Matrix.mul_assoc
      P.bath,diag_mul]
    have hs : (fun i => P.amplitude i*P.amplitude i) = P.variance := by
      funext i
      rw [← sq,P.amplitude_sq]
    rw [hs]
  have hd : diag P.vacancy * diag P.vacancy = diag P.vacancy-diag P.variance := by
    rw [diag_mul]
    ext i j
    by_cases h : i = j
    · subst j
      simp [diag,variance,vacancy]
      ring
    · simp [diag,h]
  rw [he,part,← Matrix.mul_assoc,← Matrix.mul_assoc,P.complementary,
    Matrix.mul_assoc P.bath,hd,Matrix.mul_sub,Matrix.sub_mul]

lemma env_core : P.env * P.core = P.core := by
  rw [core,mul_sub,P.env_part,show P.env * P.env = P.env-P.link*P.linkᴴ from
    eq_sub_of_add_eq' P.ee]
  abel

theorem core_projector : P.core.IsHermitian ∧ P.core*P.core = P.core := by
  have hh : P.coreᴴ = P.core := by
    rw [core,conjTranspose_sub,P.he.eq,part,conjTranspose_mul,conjTranspose_mul,
      diag_star,conjTranspose_conjTranspose,Matrix.mul_assoc]
  have he := congrArg Matrix.conjTranspose P.env_core
  rw [conjTranspose_mul,hh,P.he.eq] at he
  refine ⟨hh,?_⟩
  conv_lhs => rhs; rw [core]
  rw [mul_sub,he,part,← Matrix.mul_assoc,← Matrix.mul_assoc,P.core_bath,
    Matrix.zero_mul,Matrix.zero_mul,sub_zero]

end Cut

end

end QM.Finite.Embedding
