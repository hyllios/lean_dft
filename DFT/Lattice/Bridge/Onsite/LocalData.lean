/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.PairedSiteDensities
import QM.ManyBody.Pairing.ProjectorInverse

/-!
# Local data and free intersite blocks

Index spin modes by A up, A down, B up, B down. Specify only the
two local spin-scalar normal blocks and the down-up pair amplitudes.
Unrestricted quadratic inverse theory can then be applied to a
compatible completion.

## Main results

* `Projector.compatible` gives particle-hole compatibility.
* `Projector.realize` obtains a vacuum with the specified matrices.
-/

namespace DFT.Lattice.Bridge.Onsite

noncomputable section
open Matrix QM.ManyBody

abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ
abbrev Doubled := Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ

def defect (p : ℝ) (a : ℂ) := p * (1-p) - ‖a‖ ^ 2

structure LocalData (γ α : Mat) (p q : ℝ) (a b : ℂ) : Prop where
  a₀ : γ 0 0 = p
  a₁ : γ 1 1 = p
  a₂ : γ 0 1 = 0
  b₀ : γ 2 2 = q
  b₁ : γ 3 3 = q
  b₂ : γ 2 3 = 0
  siteA : α 1 0 = a
  siteB : α 3 2 = b

structure Projector (γ α : Mat) : Prop where
  herm : γ.IsHermitian
  skew : αᵀ = -α
  idem : nambuMatrix γ α * nambuMatrix γ α = nambuMatrix γ α

variable {γ α : Mat}

lemma Projector.antisymm (h : Projector γ α) (i j : Fin 4) : α j i = -α i j :=
  congrFun (congrFun h.skew i) j

lemma Projector.zero (h : Projector γ α) (i : Fin 4) : α i i = 0 := by
  linear_combination (h.antisymm i i) / 2

theorem Projector.compatible (h : Projector γ α) : Nambu.Compatible (nambuMatrix γ α) := by
  rintro (i | i) (j | j)
  · simp [nambuMatrix, Matrix.one_apply, eq_comm]
  · simp [nambuMatrix, h.antisymm i j]
  · simp [nambuMatrix, h.antisymm i j]
  · simp [nambuMatrix, Matrix.one_apply]

lemma Projector.selfadjoint (h : Projector γ α) : (nambuMatrix γ α).IsHermitian := by
  rw [nambuMatrix, IsHermitian, fromBlocks_conjTranspose, h.herm.eq,
    (isHermitian_one.sub h.herm.transpose).eq, conjTranspose_conjTranspose]

theorem Projector.realize (h : Projector γ α) :
    ∃ (Ψ : Fock 4) (U : Doubled), IsBogoliubovVacuum Ψ U ∧
      rdm1 Ψ = γ ∧ pairingMatrix (fockDensity Ψ) = α := by
  obtain ⟨H,e,Ψ,hq,hu,he,hp,hs,hG⟩ :=
    Nambu.projector_iff.mpr ⟨h.selfadjoint,h.idem,h.compatible⟩
  obtain ⟨U,hv⟩ := hq.vacuum hu he hp hs
  rw [generalizedRDM_blocks hu, nambuMatrix, nambuMatrix, fromBlocks_inj] at hG
  exact ⟨Ψ,U,hv,hG.1,hG.2.2.1⟩

end

end DFT.Lattice.Bridge.Onsite
