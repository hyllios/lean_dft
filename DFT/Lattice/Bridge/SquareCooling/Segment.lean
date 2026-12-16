/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.SquareCooling.Ground

/-!
# No other centered site potential supports the square density

Use the weak Hohenberg–Kohn theorem to transfer the explicit
ground state, then read the potential from its nonzero components.

## Main results

* `segment` classifies the entire mean-zero support set.
-/

namespace DFT.Lattice.Bridge.SquareCooling

noncomputable section
open Real Matrix Filter Topology
open DFT.Lattice.HK DFT.Lattice.KohnSham.Thermal Square
open Ensemble.SquareGOK (radius radius_pos radius_sq)

variable {u a β : ℝ}
open QM.Finite

variable {v : Fin 4 → ℝ}

lemma shape (hv : ∑ i, v i = 0) {E : ℝ} (he : hamN H0sq occ4 v *ᵥ wave = E • wave) :
    v = field (3 / 4) (v 0 - 3 / 4) := by
  have hh (i : Fin 6) := congrFun he i
  have h₁ := hh 1
  have h₂ := hh 2
  have h₃ := hh 3
  have h₄ := hh 4
  norm_num [Fin.sum_univ_succ,hamN,H0sq,occ4,mulVec,dotProduct,wave] at hv h₁ h₂ h₃ h₄
  funext i
  fin_cases i <;> norm_num [field] <;> linarith

def Supports (v : Fin 4 → ℝ) : Prop :=
  ∃ ψ, IsGroundState (hamN H0sq occ4 v) ψ ∧ ψ ⬝ᵥ ψ = 1 ∧ dens occ4 ψ = target

theorem segment (hv : ∑ i, v i = 0) :
    Supports v ↔ ∃ a : ℝ, |a| ≤ 3 / 4 ∧ v = field (3 / 4) a := by
  constructor
  · rintro ⟨ψ,hψ,hn,hd⟩
    have hh := ground_iff.mpr (by norm_num : |(0 : ℝ)| ≤ 3 / 4)
    have hw := (weak_hk hh hψ wave_norm hn (wave_dens.trans hd.symm)).1
    have he := shape hv (isGroundState_eigen (hamN_isSymm H0sq_isSymm _ _) hw)
    rw [he] at hw
    exact ⟨_,ground_iff.mp hw,he⟩
  rintro ⟨a,ha,rfl⟩
  exact ⟨wave,ground_iff.mpr ha,wave_norm,wave_dens⟩

end

end DFT.Lattice.Bridge.SquareCooling
