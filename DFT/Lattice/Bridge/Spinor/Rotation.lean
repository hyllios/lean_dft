/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Spinor.Ensemble
import DFT.Lattice.Bridge.Spinor.Freedom

/-!
# An invertible spin rotation can reverse representability

Ordinary hopping forbids opposite local polarizations.
A half-turn about the second spin axis exchanges the allowed
and forbidden cases in the fixed measurement frame.

## Main results

* `rotation` compares the two hopping matrices.
* `transverse` separates matrix data with identical diagonal charges.
-/

namespace DFT.Lattice.Bridge.Spinor

noncomputable section
open Matrix Current
open scoped ComplexConjugate ComplexOrder

def up (a : ℂ) : Vec := ![a,0]
def down (a : ℂ) : Vec := ![0,a]
def flip : Mat := !![0,1;-1,0]

lemma up_ne {a : ℂ} (ha : a ≠ 0) : up a ≠ 0 :=
  fun h => ha (congrFun h 0)

lemma down_ne {a : ℂ} (ha : a ≠ 0) : down a ≠ 0 :=
  fun h => ha (congrFun h 1)

lemma flip_up (a : ℂ) : flip *ᵥ up a = down (-a) := by
  ext i
  fin_cases i <;> simp [flip,up,down,mulVec,dotProduct,Fin.sum_univ_two]

lemma flip_down (a : ℂ) : flip *ᵥ down a = up a := by
  ext i
  fin_cases i <;> simp [flip,up,down,mulVec,dotProduct,Fin.sum_univ_two]

theorem rotation {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Fits 1 (block (up a)) (block (up b)) ∧ ¬ Ensemble 1 (up a) (down b) ∧
    Fits flip (block (up a)) (block (down b)) ∧ ¬ Ensemble flip (up a) (up b) := by
  rw [representable (up_ne ha) (up_ne hb),ensemble_iff (up_ne ha) (down_ne hb),
    representable (up_ne ha) (down_ne hb),ensemble_iff (up_ne ha) (up_ne hb),
    one_mulVec,one_mulVec,flip_up,flip_down]
  simp only [down_ne hb,down_ne (neg_ne_zero.mpr hb),and_false,or_false]
  simp [up,down,dotProduct,Fin.sum_univ_two,ha,hb]

def plus : Vec := ![1/2,1/2]
def minus : Vec := ![1/2,-1/2]

theorem transverse :
    (∀ i, block plus i i = 1/4 ∧ block minus i i = 1/4) ∧
    block plus ≠ block minus ∧ Fits 1 (block plus) (block plus) ∧
    ¬ Ensemble 1 plus minus := by
  have hp : plus ≠ 0 := fun h => by have he := congrFun h 0; norm_num [plus] at he
  have hm : minus ≠ 0 := fun h => by have he := congrFun h 0; norm_num [minus] at he
  rw [representable hp hp,ensemble_iff hp hm,one_mulVec,one_mulVec]
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [block,vecMulVec_apply,plus,minus]
  · intro h
    have he := congrArg (fun M : Mat => M 0 1) h
    norm_num [block,vecMulVec_apply,plus,minus] at he
  · exact (dotProduct_star_self_pos_iff.mpr hp).ne'
  simp only [hm,and_false,or_false,not_ne_iff]
  norm_num [plus,minus,dotProduct,Fin.sum_univ_two]

end

end DFT.Lattice.Bridge.Spinor
