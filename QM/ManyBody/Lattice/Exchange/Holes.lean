/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Lattice.Exchange.Hopping
import QM.ManyBody.Lattice.HubbardParticleHole

/-!
# Simultaneous particle–hole transformation of both spin species

Choose the same sublattice sign for both spin blocks. A diagonal
phase corrects for the fermion ordering in the complement operator.

## Main results

* `unit_left` and `unit_right` give a unitary transformation.
* `flip_cre` and `flip_ann` exchange particles with holes.
* `flip_charge` reflects the site charge around one.
-/

namespace QM.ManyBody.Exchange

noncomputable section
open Matrix Finset
open scoped InnerProductSpace

variable {M : ℕ}

def colour (A : Finset (Fin M)) : Fin (M + M) → ℂ :=
  Fin.addCases (sublatticeSign A) (sublatticeSign A)

def phase (A : Finset (Fin M)) (s : Finset (Fin (M + M))) :=
  ∏ i ∈ s, (-1 : ℂ)^(i : ℕ) * colour A i

def flip (A : Finset (Fin M)) : Op M := ph * Matrix.diagonal (phase A)

variable (A : Finset (Fin M))

lemma colour_up (i : Fin M) : colour A (upM i) = sublatticeSign A i := by
  simp [colour,upM]

lemma colour_dn (i : Fin M) : colour A (dnM i) = sublatticeSign A i := by
  simp only [colour,dnM,Fin.addCases_right]

lemma dichotomy (i : Fin (M + M)) : colour A i = 1 ∨ colour A i = -1 := by
  rcases upM_or_dnM i with ⟨j,rfl⟩|⟨j,rfl⟩ <;>
    simp only [colour_up,colour_dn,sublatticeSign] <;> split_ifs <;> simp

lemma colour_sq (i : Fin (M + M)) : colour A i * colour A i = 1 := by
  rcases dichotomy A i with h|h <;> simp [h]

lemma colour_real (i : Fin (M + M)) : star (colour A i) = colour A i := by
  rcases dichotomy A i with h|h <;> simp [h]

lemma phase_real : (Matrix.diagonal (phase A))ᴴ = Matrix.diagonal (phase A) := by
  ext s t
  by_cases hs : s = t
  · subst t
    simp [phase,colour_real]
  · simp [hs,Ne.symm hs]

lemma phase_square : Matrix.diagonal (phase A) * Matrix.diagonal (phase A) = 1 := by
  have he : ∀ s, phase A s * phase A s = 1 := by
    intro s
    rw [phase,← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [mul_mul_mul_comm,sign_mul_self,colour_sq,one_mul]
  rw [diagonal_mul_diagonal]
  simp [he]

theorem unit_left : (flip A)ᴴ * flip A = 1 := by
  rw [flip,conjTranspose_mul,phase_real,ph_isHermitian.eq,Matrix.mul_assoc,
    ← Matrix.mul_assoc ph,ph_mul_ph,one_mul,phase_square]

theorem unit_right : flip A * (flip A)ᴴ = 1 := by
  rw [flip,conjTranspose_mul,phase_real,ph_isHermitian.eq,Matrix.mul_assoc,
    ← Matrix.mul_assoc (Matrix.diagonal _),phase_square,one_mul,ph_mul_ph]

lemma phase_cre (i : Fin (M + M)) :
    Matrix.diagonal (phase A)*cre i =
      ((-1 : ℂ)^(i : ℕ)*colour A i) • (cre i*Matrix.diagonal (phase A)) := by
  ext t s
  rw [diagonal_mul,Matrix.smul_apply,mul_diagonal]
  by_cases h : i ∉ s ∧ t = insert i s
  · obtain ⟨hi,rfl⟩ := h
    simp [cre,hi,phase,Finset.prod_insert,mul_left_comm,mul_comm]
  · simp [cre,h]

theorem flip_cre (i : Fin (M + M)) : flip A * cre i * (flip A)ᴴ = colour A i • ann i := by
  rw [flip,conjTranspose_mul,phase_real,ph_isHermitian.eq,Matrix.mul_assoc ph _ (cre i),
    phase_cre,Matrix.mul_smul,Matrix.smul_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Matrix.diagonal _),phase_square,one_mul,← Matrix.mul_assoc,
    ph_cre_ph,smul_smul,mul_comm _ (colour A i),mul_assoc,sign_mul_self,mul_one]

theorem flip_ann (i : Fin (M + M)) : flip A * ann i * (flip A)ᴴ = colour A i • cre i := by
  have h := congrArg Matrix.conjTranspose (flip_cre A i)
  simpa [ann,conjTranspose_mul,Matrix.mul_assoc,colour_real] using h

lemma flip_prod (X Y : Op M) :
    flip A * (X*Y) * (flip A)ᴴ = (flip A * X * (flip A)ᴴ)*(flip A * Y * (flip A)ᴴ) := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (flip A)ᴴ,unit_left,one_mul]

lemma flip_num (i : Fin (M + M)) : flip A * num i * (flip A)ᴴ = 1-num i := by
  rw [num,flip_prod,flip_cre,flip_ann,Matrix.smul_mul,Matrix.mul_smul,smul_smul,colour_sq,
    one_smul]
  rw [ann_mul_cre_eq,ite_eq_left rfl]

theorem flip_charge (i : Fin M) : flip A * charge i * (flip A)ᴴ = 1+1-charge i := by
  rw [charge,mul_add,add_mul,flip_num,flip_num]
  abel

end

end QM.ManyBody.Exchange
