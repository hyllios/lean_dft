/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Embedding.Subtraction

/-!
# Opposite interactions with the same one-particle data

Use the down-spin particle–hole map to compare up-spin data.
For down spins compose it with the full transformation. The
result covers all Matsubara frequencies without truncation.

## Main results

* `opposite_interactions` gives the same one-body matrices,
  time kernels and frequency transforms in both spin blocks.
-/

namespace DFT.Lattice.Bridge.Embedding

noncomputable section
open Matrix Real QM.Finite
open scoped InnerProductSpace
open QM.ManyBody QM.ManyBody.Exchange

variable {M : ℕ} {t : Bonds M} {A : Finset (Fin M)}

def Same (H K : Op M) (X Y : Op M) : Prop :=
  ∀ β : ℝ, thermal H β (Y*X) = thermal K β (Y*X) ∧
    (∀ τ, matsubaraGreen H β (-1) X Y τ = matsubaraGreen K β (-1) X Y τ) ∧
    ∀ ω, matsubaraTransform H β (-1) X Y ω = matsubaraTransform K β (-1) X Y ω

lemma identical {H K V X Y : Op M} (hH : H.IsHermitian) (hK : K.IsHermitian)
    (hl : Vᴴ * V = 1) (hr : V * Vᴴ = 1)
    (he : rotate V H = K) (hx : rotate V X = X) (hy : rotate V Y = Y) :
    Same H K X Y := by
  intro β
  have hh (τ : ℝ) : matsubaraGreen H β (-1) X Y τ = matsubaraGreen K β (-1) X Y τ := by
    rw [green_transport hl hr hH hK he,hx,hy]
  refine ⟨?_,hh,?_⟩
  · rw [thermal_transport hl hr hH hK he,rotate_mul hl,hy,hx]
  · intro ω
    simp only [matsubaraTransform,hh]

def other (A : Finset (Fin M)) := flip A * phDn A

lemma other_rotate (A : Finset (Fin M)) (X : Op M) :
    rotate (other A) X = rotate (flip A) (rotate (phDn A) X) := by
  simp only [rotate,other,conjTranspose_mul,Matrix.mul_assoc]

lemma other_unit (A : Finset (Fin M)) :
    (other A)ᴴ * other A = 1 ∧ other A * (other A)ᴴ = 1 := by
  rw [other,conjTranspose_mul]
  constructor
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc (flip A)ᴴ,unit_left,one_mul,
      phDn_conjTranspose_mul]
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc (phDn A),phDn_mul_conjTranspose,one_mul,unit_right]

lemma other_ann (A : Finset (Fin M)) (i : Fin M) :
    rotate (other A) (ann (dnM i)) = ann (dnM i) := by
  rw [other_rotate,rotate,rotate,phDn_ann_dnM,Matrix.mul_smul,Matrix.smul_mul,flip_cre,
    smul_smul,← colour_dn,colour_sq,one_smul]

lemma other_cre (A : Finset (Fin M)) (i : Fin M) :
    rotate (other A) (cre (dnM i)) = cre (dnM i) := by
  rw [other_rotate,rotate,rotate,phDn_cre_dnM,Matrix.mul_smul,Matrix.smul_mul,flip_ann,
    smul_smul,← colour_dn,colour_sq,one_smul]

theorem opposite_interactions (ht : t.IsSymm) (ha : Crosses t A) (U : Fin M → ℝ)
    (i j : Fin M) :
    Same (hubbardHamPH t U) (hubbardHamPH t (-U)) (ann (upM i)) (cre (upM j)) ∧
    Same (hubbardHamPH t U) (hubbardHamPH t (-U)) (ann (dnM i)) (cre (dnM j)) := by
  have he : rotate (phDn A) (hubbardHamPH t U) = hubbardHamPH t (-U) :=
    phDn_hubbardHamPH A ht ha U
  have hf : rotate (other A) (hubbardHamPH t U) = hubbardHamPH t (-U) := by
    rw [other_rotate,he,full_symmetry ht ha]
  have hp := hubbardHamPH_isHermitian ht U
  have hn := hubbardHamPH_isHermitian ht (-U)
  exact ⟨identical hp hn (phDn_conjTranspose_mul A) (phDn_mul_conjTranspose A)
    he (phDn_ann_upM A i) (phDn_cre_upM A j),
    identical hp hn (other_unit A).1 (other_unit A).2 hf (other_ann A i) (other_cre A j)⟩

end

end DFT.Lattice.Bridge.Embedding
