/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.ManyBody.Bose.Hubbard.Neighbourhood

/-!
# Gibbs states of a site with six unit hopping terms

## Main results

* `gibbs_bound` applies the stationary bound at every inverse temperature.
-/

noncomputable section

namespace QM.ManyBody.Bose.Hubbard

open Matrix Filter Topology Real
open scoped ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open QM.Finite

variable {k : ℕ} {W : Op ι} {b : Fin 6 → Op ι} {U μ h ρ z : ℝ}

lemma hermitian (k : ℕ) (hw : W.IsHermitian) (b : Fin 6 → Op ι) (U μ h : ℝ) :
    (hamiltonian k W b U μ h).IsHermitian := by
  have hp : (potential k U μ)ᴴ = potential k U μ := by
    simp [potential, diagonal_conjTranspose]
  rw [IsHermitian, hamiltonian, coupled, conjTranspose_sub, conjTranspose_sub,
    conjTranspose_add, embed_star, hp, bath_star, hw.eq, conjTranspose_mul,
    conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose]
  abel

variable [Nonempty ι]

def thermal (k : ℕ) (hw : W.IsHermitian) (b : Fin 6 → Op ι) (U μ h β : ℝ) :
    State (Level k × ι) where
  R := gibbs (hamiltonian k W b U μ h) β
  pos := (gibbs_posDef (hermitian k hw b U μ h) β).posSemidef
  tr := trace_gibbs (hermitian k hw b U μ h) β

theorem gibbs_bound {β : ℝ} (hw : W.IsHermitian) (hu : 0 < U)
    (hr : 0 < ρ) (hl : ρ < 1) (hh : |h| ≤ 1)
    (hs : Homogeneous (thermal k hw b U μ h β) b ρ z) :
    floorBound U ρ ≤ ρ - z ^ 2 :=
  stationary_bound hu hr hl hh hs (commute_gibbs (hermitian k hw b U μ h) β)

end QM.ManyBody.Bose.Hubbard
