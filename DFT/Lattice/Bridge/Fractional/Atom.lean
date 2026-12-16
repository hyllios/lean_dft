/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.KohnSham.FractionalNumber
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fractional spin and charge on one Hubbard atom

The four diagonal probabilities suffice because the two spin
numbers and interaction are diagonal in the occupation basis.
The free coordinate at fixed spin densities is double occupation.

## Main results

* `atom_range` characterizes all possible double occupations.
* `atom_repulsive` and `atom_attractive` give both ground surfaces.
-/

namespace DFT.Lattice.Bridge.Fractional

noncomputable section
open Real

variable {t U θ ν : ℝ}

variable {x y z a b Δ : ℝ}

structure Law where
  p : Fin 4 → ℝ
  pos : ∀ i, 0 ≤ p i
  mass : ∑ i, p i = 1

def up (P : Law) := P.p 1 + P.p 3
def down (P : Law) := P.p 2 + P.p 3
def pairs (P : Law) := P.p 3
def size (P : Law) := up P + down P

def least (n : ℝ) := max (n - 1) 0

lemma bounds (P : Law) :
    up P ∈ Set.Icc (0 : ℝ) 1 ∧ down P ∈ Set.Icc (0 : ℝ) 1 ∧
    least (size P) ≤ pairs P ∧ pairs P ≤ min (up P) (down P) := by
  have hh := P.mass
  rw [Fin.sum_univ_four] at hh
  have h0 := P.pos 0
  have h1 := P.pos 1
  have h2 := P.pos 2
  have h3 := P.pos 3
  simp only [Set.mem_Icc,least,size,up,down,pairs,le_min_iff,max_le_iff]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
    ⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem atom_range (x y z : ℝ) :
    (∃ P : Law, up P = x ∧ down P = y ∧ pairs P = z) ↔
      least (x + y) ≤ z ∧ z ≤ min x y := by
  constructor
  · rintro ⟨P,rfl,rfl,rfl⟩
    exact (bounds P).2.2
  rintro ⟨hl,hu⟩
  obtain ⟨h0,h3⟩ := max_le_iff.mp hl
  obtain ⟨h1,h2⟩ := le_min_iff.mp hu
  let P : Law := ⟨![1-x-y+z,x-z,y-z,z],by
    intro i
    fin_cases i <;> norm_num <;> linarith,by simp [Fin.sum_univ_four]; ring⟩
  exact ⟨P,by simp [P,up],by simp [P,down],rfl⟩

lemma feasible (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    least (x+y) ≤ min x y := by
  rw [least,max_le_iff,le_min_iff,le_min_iff]
  exact ⟨⟨by linarith [hy.2],by linarith [hx.2]⟩,hx.1,hy.1⟩

def atomicCosts (U x y : ℝ) :=
  {e | ∃ P : Law, up P = x ∧ down P = y ∧ U * pairs P = e}

theorem atom_repulsive (hu : 0 ≤ U) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    IsLeast (atomicCosts U x y) (U * least (x + y)) := by
  obtain ⟨P,hp,hq,hr⟩ := (atom_range _ _ _).mpr ⟨le_rfl,feasible hx hy⟩
  refine ⟨⟨P,hp,hq,by rw [hr]⟩,?_⟩
  rintro e ⟨Q,rfl,rfl,rfl⟩
  exact mul_le_mul_of_nonneg_left (bounds Q).2.2.1 hu

theorem atom_attractive (hu : U ≤ 0) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    IsLeast (atomicCosts U x y) (U * ((x + y - |x - y|) / 2)) := by
  have he : (x + y - |x - y|) / 2 = min x y := by
    rcases le_total x y with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  rw [he]
  obtain ⟨P,hp,hq,hr⟩ := (atom_range _ _ _).mpr ⟨feasible hx hy,le_rfl⟩
  refine ⟨⟨P,hp,hq,by rw [hr]⟩,?_⟩
  rintro e ⟨Q,rfl,rfl,rfl⟩
  exact mul_le_mul_of_nonpos_left (bounds Q).2.2.2 hu

end

end DFT.Lattice.Bridge.Fractional
