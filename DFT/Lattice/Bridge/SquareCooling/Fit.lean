/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.SquareCooling.Saturation

/-!
# The mean-zero field at the exact square density

A scalar intermediate value argument suffices for existence.
Uniqueness for all site fields then eliminates both the hidden
component and the remaining transverse field direction.

## Main results

* `fixed_density` identifies the full thermal inverse at every temperature.
-/

namespace DFT.Lattice.Bridge.SquareCooling

noncomputable section
open Real Matrix Filter Topology
open DFT.Lattice.HK DFT.Lattice.KohnSham.Thermal Square
open Ensemble.SquareGOK (radius radius_pos radius_sq)

variable {u a β : ℝ}

def target : Fin 4 → ℝ := ![1/5,4/5,4/5,1/5]

def fit (β : ℝ) :=
  if hb : 0 < β then (exists_bias hb).choose else 3 / 4

lemma fit_spec (hb : 0 < β) :
    3 / 4 < fit β ∧ contrast β (fit β) 0 = 3 / 5 := by
  rw [fit,dite_eq_left hb]
  exact (exists_bias hb).choose_spec

lemma centered (u a : ℝ) : ∑ i, field u a i = 0 := by
  simp [field,Fin.sum_univ_succ]
  ring

lemma central_profile : profile (3/5) 0 = target := by
  funext i
  fin_cases i <;> norm_num [profile,target]

lemma realizes (hb : 0 < β) : density squareInternal β (field (fit β) 0) = target := by
  rw [formula,(fit_spec hb).2,show contrast β 0 (fit β) = 0 by simp [contrast],central_profile]

theorem fixed_density (hb : 0 < β) (v : Fin 4 → ℝ) :
    ((∑ i, v i) = 0 ∧ density squareInternal β v = target) ↔ v = field (fit β) 0 := by
  have hr : ∀ i, 0 < target i ∧ target i < 1 := by
    intro i
    fin_cases i <;> norm_num [target]
  have hs : ∑ i, target i = (2 : ℝ) := by norm_num [target,Fin.sum_univ_succ]
  have hh := existsUnique_potential square_hermitian hb (by decide) (by decide) hr
    (by simpa using hs)
  constructor
  · intro h
    exact hh.unique h ⟨centered _ _,realizes hb⟩
  rintro rfl
  exact ⟨centered _ _,realizes hb⟩

end

end DFT.Lattice.Bridge.SquareCooling
