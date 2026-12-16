/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Onsite.LocalData

/-!
# A shared defect for two locally unpolarized sites

Each normal diagonal entry equals the total squared couplings of its
Nambu column. The missing local contribution is entirely intersite.
Symmetry of normal magnitudes and antisymmetry of pairing then force
the two site defects to agree.

## Main results

* `Projector.column_sum` is the diagonal projection identity.
* `balance` gives the necessary local condition.
-/

namespace DFT.Lattice.Bridge.Onsite

noncomputable section
open Matrix QM.ManyBody

def link (γ α : Mat) (i j : Fin 4) := ‖γ j i‖ ^ 2 + ‖α j i‖ ^ 2

variable {γ α : Mat} {p q : ℝ} {a b : ℂ}

lemma Projector.symm (h : Projector γ α) (i j : Fin 4) :
    link γ α i j = link γ α j i := by
  have he : γ i j = star (γ j i) := (h.herm.apply i j).symm
  unfold link
  rw [he, h.antisymm i j, norm_neg, norm_star]

theorem Projector.column_sum (h : Projector γ α) (i : Fin 4) :
    ∑ j, link γ α i j = (γ i i).re := by
  have he := h.idem
  rw [nambuMatrix, fromBlocks_multiply, fromBlocks_inj] at he
  have hd : (γᴴ * γ + αᴴ * α) i i = γ i i := by rw [h.herm.eq,he.1]
  rw [← hd, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib,
    Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [link, conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.add_re, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem balance (h : Projector γ α) (d : LocalData γ α p q a b) :
    defect p a = defect q b ∧ 0 ≤ defect p a := by
  have h₀ := h.column_sum 0
  have h₁ := h.column_sum 1
  have h₂ := h.column_sum 2
  have h₃ := h.column_sum 3
  simp only [Fin.sum_univ_four, h.symm 1 0, h.symm 2 0, h.symm 2 1, h.symm 3 0,
    h.symm 3 1, h.symm 3 2] at h₀ h₁ h₂ h₃
  have hA : link γ α 0 1 = ‖a‖ ^ 2 := by
    rw [h.symm, link, d.a₂, h.antisymm 1 0, d.siteA]
    simp
  have hB : link γ α 2 3 = ‖b‖ ^ 2 := by
    rw [h.symm, link, d.b₂, h.antisymm 3 2, d.siteB]
    simp
  have diag (i : Fin 4) : link γ α i i = ‖γ i i‖ ^ 2 := by simp [link,h.zero]
  simp only [diag, hA, hB, d.a₀, d.a₁, d.b₀, d.b₁, Complex.ofReal_re,
    Complex.norm_real,Real.norm_eq_abs,sq_abs] at h₀ h₁ h₂ h₃
  have nn (i j) : 0 ≤ link γ α i j := by unfold link; positivity
  unfold defect
  constructor
  · linarith
  · linarith [nn 0 2, nn 0 3]

end

end DFT.Lattice.Bridge.Onsite
