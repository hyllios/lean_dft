/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.SpinBreaking.Doubles

/-!
# What the symmetric dimer density misses

Neither a change in the real double-excitation amplitude nor
the spin instability changes the charge density. The spin
and the double occupation distinguish the states.

## Main results

* `all_ratios` gives the observables for an arbitrary real CI ratio.
* `exact_data` computes the double occupation on the normalized ground line.
-/

namespace DFT.Lattice.Bridge.SpinBreaking

noncomputable section
open Real Matrix HubbardDimer
open scoped ComplexConjugate

def liftReal (u : Fin 4 → ℝ) : Sector :=
  ⟨↑(u 0),↑(u 3),↑(u 1),↑(u 2),0,0⟩

def mixture (a r : ℝ) := liftReal (a • (basis *ᵥ ![1,r]))

lemma mixture_eq (a r : ℝ) : mixture a r =
    let d := a*(1+r)/2
    let s := a*(1-r)/2
    (⟨↑d,↑d,↑s,↑s,0,0⟩ : Sector) := by
  dsimp only [mixture,liftReal,basis]
  congr 1 <;> norm_num [Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;> ring

lemma mix_norm (a r : ℝ) : (mixture a r).unit ↔ a^2*(1+r^2) = 1 := by
  rw [mixture_eq]
  simp only [Sector.unit,Sector.ionic,Sector.neutral,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,norm_zero]
  constructor <;> intro he <;> linarith

theorem all_ratios {a r : ℝ} (ha : a ^ 2 * (1 + r ^ 2) = 1) :
    let s := mixture a r
    s.unit ∧ s.left = 1 ∧ s.right = 1 ∧ s.spin = 0 ∧ s.ionic = (1+r)^2/(2*(1+r^2)) := by
  refine ⟨(mix_norm a r).mpr ha,?_⟩
  rw [mixture_eq]
  simp only [Sector.left,Sector.right,Sector.ionic,Sector.neutral,Sector.spin,sub_self,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,norm_zero]
  refine ⟨by linarith,by linarith,by norm_num,?_⟩
  field_simp
  linear_combination 2*(1+r)^2 * ha

def exactDouble (t U : ℝ) := (1-U/cH t U)/2

theorem exact_data {t : ℝ} (ht : 0 < t) (U : ℝ) :
    let s := liftReal (hubDGround t U)
    s.unit ∧ s.left = 1 ∧ s.right = 1 ∧ s.spin = 0 ∧ s.ionic = exactDouble t U := by
  have hn : (liftReal (hubDGround t U)).unit := by
    have hh := hubDGround_norm (U := U) ht.ne'
    simp only [dotProduct,Fin.sum_univ_succ] at hh
    simp only [Sector.unit,Sector.ionic,Sector.neutral,liftReal,
      Complex.norm_real,Real.norm_eq_abs,sq_abs,norm_zero]
    norm_num at hh
    linarith
  have he := hn
  rw [(ci_ground ht U).2] at he
  have hm := all_ratios ((mix_norm _ _).mp he)
  rw [mixture,← (ci_ground ht U).2] at hm
  refine ⟨hn,hm.2.1,hm.2.2.1,hm.2.2.2.1,?_⟩
  have hp := nH_pos (U := U) ht.ne'
  have hc := (abs_nonneg U).trans_lt (abs_lt_cH (t := t) ht.ne')
  simp only [liftReal,Sector.ionic,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  change ((cH t U-U)/2/nH t U)^2 + ((cH t U-U)/2/nH t U)^2 = (1-U/cH t U)/2
  field_simp
  rw [nH_sq ht.ne']
  ring

end

end DFT.Lattice.Bridge.SpinBreaking
