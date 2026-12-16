/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Embedding.Count

/-!
# Canonical environment partners

Normalize only the columns with nonzero variance, using real
inversion at zero to keep zero columns for the pinned occupations.

## Main results

* `Cut.bath_gram` proves orthonormality on the active indices.
* `Cut.factorization` recovers the full fragment-to-environment block.
* `Cut.complementary` pairs occupations summing to one.
-/

namespace QM.Finite.Embedding

noncomputable section
open Matrix Real
open scoped ComplexOrder

variable {F E : Type*} [Fintype F] [Fintype E] [DecidableEq F]

namespace Cut

lemma diag_mul (f g : F → ℝ) : diag f * diag g = diag (fun i => f i*g i) := by
  simp [diag,diagonal_mul_diagonal]

omit [Fintype F] in
lemma diag_star (f : F → ℝ) : (diag f)ᴴ = diag f := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [diag]
  · simp [diag,h,Ne.symm h]

lemma diag_comm (f g : F → ℝ) : diag f * diag g = diag g * diag f := by
  rw [diag_mul,diag_mul]
  simp [mul_comm]

variable (P : Cut F E)

def reciprocal (i : F) := (P.amplitude i)⁻¹
def vacancy (i : F) := 1-P.occ i
def mask (i : F) := if P.variance i = 0 then (0 : ℝ) else 1

def bath := P.partners * diag P.reciprocal

lemma mask_eq (i : F) : P.mask i = P.reciprocal i * P.amplitude i := by
  unfold mask reciprocal
  rw [← P.amplitude_sq]
  by_cases h : P.amplitude i = 0 <;> simp [h]

theorem bath_gram : P.bathᴴ * P.bath = diag P.mask := by
  rw [bath,conjTranspose_mul,diag_star,Matrix.mul_assoc,← Matrix.mul_assoc P.partnersᴴ,
    P.gram,diag_mul,diag_mul]
  congr 1
  funext i
  change P.reciprocal i * (P.variance i * P.reciprocal i) = _
  rw [← P.amplitude_sq,P.mask_eq,reciprocal]
  by_cases h : P.amplitude i = 0
  · simp [h]
  · field_simp

lemma recover : P.bath * diag P.amplitude = P.partners := by
  rw [bath,Matrix.mul_assoc,diag_mul,← sub_eq_zero,
    show ∀ D : Matrix F F ℂ, P.partners*D-P.partners = P.partners*(D-1) by
      intro D; rw [Matrix.mul_sub,Matrix.mul_one],
    ← conjTranspose_mul_self_mul_eq_zero,P.gram,Matrix.mul_sub,Matrix.mul_one,diag_mul]
  apply sub_eq_zero.mpr
  congr 1
  funext i
  change P.variance i * (P.reciprocal i * P.amplitude i) = P.variance i
  rw [← P.mask_eq,mask]
  split <;> simp_all

theorem factorization : P.link = P.bath * diag P.amplitude * P.modesᴴ := by
  rw [P.recover,partners,Matrix.mul_assoc,P.complete,Matrix.mul_one]

lemma partner_action : P.env * P.partners = P.partners * diag P.vacancy := by
  have hh : P.env*P.link = P.link-P.link*P.frag := eq_sub_of_add_eq' P.ef
  have hd : diag P.vacancy = 1-diag P.occ := by
    ext i j
    by_cases h : i = j <;> simp [vacancy,diag,h]
  rw [partners,← Matrix.mul_assoc,hh,Matrix.sub_mul,Matrix.mul_assoc P.link P.frag,
    P.eigen,hd,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_assoc]

theorem complementary : P.env * P.bath = P.bath * diag P.vacancy := by
  rw [bath,← Matrix.mul_assoc,P.partner_action,Matrix.mul_assoc,diag_comm,
    ← Matrix.mul_assoc]

end Cut

end

end QM.Finite.Embedding
