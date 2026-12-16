/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Green.HubbardDimer

/-!
# Real-frequency window of the interacting Hubbard dimer

Write the frequency as U/2 + w, and use e = t for bonding
and e = -t for antibonding. Both rational denominators are
strictly negative in the open chemical gap.

## Main results

* `chemical` places the full interval in the two-electron gap.
* `bonding` and `antibonding` evaluate the two real continuations.
-/

namespace DFT.Lattice.Bridge.Propagator

noncomputable section
open Real Matrix QM.Green QM.Green.Dimer
open scoped InnerProductSpace
open QM.ManyBody
attribute [local irreducible] dimerH

lemma site_blocks (i : Fin 4) : projB rD i i = 1/2 ∧ projA rD i i = 1/2 := by
  have he : (rD : ℂ)*(rD : ℂ) = 1/2 := by
    have hh : 2*(rD : ℂ)*(rD : ℂ) = 1 := by exact_mod_cast rD_rel
    linear_combination hh/2
  simp only [projA,projB,Matrix.add_apply,vecMulVec_apply,Pi.star_apply]
  fin_cases i <;> simpa [bUp,bDn,aUp,aDn] using he

def width (t U : ℝ) := cD t U/2-t

def Inside (t U w : ℝ) : Prop := |w| < width t U

def denom (t U e w : ℝ) := (w-e)^2-(cD t U/2)^2

def channel (t U e w : ℝ) := (w-3*e)/denom t U e w

def bond (t U : ℝ) :=
  gB t U (cD t U) (1/2+2*t/cD t U) (1/2-2*t/cD t U)

def anti (t U : ℝ) :=
  gA t U (cD t U) (1/2+2*t/cD t U) (1/2-2*t/cD t U)

variable {t U w e : ℝ}

lemma strong_split (ht : 0 < t) (hu : 0 < U) : 4*t < cD t U := by
  nlinarith [cD_sq (t := t) (U := U),cD_pos (U := U) ht.ne']

theorem chemical (ht : 0 < t) (hw : Inside t U w) :
    IsChemGap (dimerH t U) 2 ((U-cD t U)/2) (U/2+w) := by
  unfold Inside width at hw
  obtain ⟨hl,hr⟩ := abs_lt.mp hw
  constructor
  · intro Φ hp
    have hh := particle_bound (U := U) (t := t) Φ hp
    rw [abs_of_pos ht] at hh
    exact le_trans (by linarith) hh
  intro m Φ hm hp
  have he : m = 1 := by omega
  subst m
  have hh := le_one_particle (t := t) (U := U) Φ hp
  rw [abs_of_pos ht] at hh
  linarith

lemma sides (hw : Inside t U w) (he : |e| = t) :
    0 < w-e+cD t U/2 ∧ w-e-cD t U/2 < 0 := by
  have hh := abs_sub_le w 0 e
  rw [sub_zero,zero_sub,abs_neg,he] at hh
  unfold Inside width at hw
  exact ⟨by linarith [neg_le_abs (w-e)],by linarith [le_abs_self (w-e)]⟩

lemma negative (hw : Inside t U w) (he : |e| = t) : denom t U e w < 0 := by
  obtain ⟨ha,hb⟩ := sides hw he
  rw [denom,sq_sub_sq]
  exact mul_neg_of_pos_of_neg ha hb

lemma combine (ht : 0 < t) (hw : Inside t U w) (he : |e| = t) :
    (1/2+2*e/cD t U)/(w-e+cD t U/2) + (1/2-2*e/cD t U)/(w-e-cD t U/2) =
    channel t U e w := by
  have hc := cD_pos (U := U) ht.ne'
  obtain ⟨ha,hb⟩ := sides hw he
  rw [channel,denom,sq_sub_sq,div_add_div _ _ ha.ne' hb.ne]
  congr 1
  field_simp
  ring

theorem bonding (ht : 0 < t) (hw : Inside t U w) :
    bond t U ((U/2+w : ℝ) : ℂ) = (channel t U t w : ℂ) := by
  rw [bond,gB,← combine ht hw (abs_of_pos ht)]
  push_cast
  ring

theorem antibonding (ht : 0 < t) (hw : Inside t U w) :
    anti t U ((U/2+w : ℝ) : ℂ) = (channel t U (-t) w : ℂ) := by
  rw [anti,gA,← combine ht hw (show |-t| = t by simp [abs_of_pos ht])]
  push_cast
  ring

end

end DFT.Lattice.Bridge.Propagator
