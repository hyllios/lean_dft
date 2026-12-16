/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Polariton.Ground

/-!
# Oscillator and charge moments in the two parity sectors

## Main results

* `charge_moment` and `position_moment` give the diagonal oscillator strengths.
* `mixed_moment` has nonzero overlap but zero first moment.
-/

namespace DFT.Lattice.Bridge.Polariton

noncomputable section
open Matrix Real
open Crossing

def n (d g : ℝ) := (d+1)/P d g
def first (d g : ℝ) (x y : Vector4) :=
  x ⬝ᵥ (vibration d g *ᵥ y) - bottom d g * (x ⬝ᵥ y)
def electronic (d g : ℝ) := charge *ᵥ ground d g
def bosonic (d g : ℝ) := position *ᵥ ground d g

variable {g : ℝ}

lemma products (hg : 0 < g) (d : ℝ) :
    a g (center d)^2 = (1+n d g)/2 ∧ b g (center d)^2 = (1-n d g)/2 ∧
    a g (center d)*b g (center d) = g/P d g := by
  obtain ⟨hl,hr,_,he⟩ := mixing hg (center d)
  have hc : center d / radius g (center d) = n d g := by
    unfold n P
    rw [show (d+1 : ℝ) = 2*center d by unfold center; ring,mul_div_mul_left _ _ two_ne_zero]
  rw [loWeight,hc] at hl
  rw [hiWeight,hc] at hr
  exact ⟨hl,hr,he⟩

lemma cancellation (hg : 0 < g) (d : ℝ) :
    P d g / 2 - (d+1)*n d g/2 - 2*g*(g/P d g) = 0 := by
  have hp := P_pos hg d
  unfold n
  field_simp
  linarith [P_sq d g]

lemma pair_form (d g x y u v : ℝ) :
    first d g ![0,0,x,y] ![0,0,u,v] =
      (d-bottom d g)*(x*u) + (1-bottom d g)*(y*v) + g*(x*v+y*u) := by
  rw [first,coupling]
  simp [mulVec,dotProduct,Fin.sum_univ_succ]
  ring

theorem charge_moment (hg : 0 < g) (d : ℝ) :
    electronic d g ⬝ᵥ electronic d g = 1 ∧
    first d g (electronic d g) (electronic d g) = d*n d g := by
  obtain ⟨ha,hb,hc⟩ := products hg d
  rw [electronic,(probes d g).1,pair_form]
  constructor
  · simp [dotProduct,Fin.sum_univ_succ]
    linarith
  simp only [neg_mul,mul_neg,neg_sq,← sq,bottom]
  rw [ha,hb,mul_comm (b g _) (a g _),hc,center]
  linarith [cancellation hg d]

theorem position_moment (hg : 0 < g) (d : ℝ) :
    bosonic d g ⬝ᵥ bosonic d g = 1 ∧ first d g (bosonic d g) (bosonic d g) = n d g := by
  obtain ⟨ha,hb,hc⟩ := products hg d
  rw [bosonic,(probes d g).2,pair_form]
  constructor
  · simp [dotProduct,Fin.sum_univ_succ]
    linarith
  simp only [neg_mul,mul_neg,neg_sq,← sq,bottom]
  rw [ha,hb,mul_comm (b g _) (a g _),hc,center]
  linarith [cancellation hg d]

theorem mixed_moment (hg : 0 < g) (d : ℝ) :
    electronic d g ⬝ᵥ bosonic d g = -2*g/P d g ∧
    first d g (electronic d g) (bosonic d g) = 0 := by
  obtain ⟨ha,hb,hc⟩ := products hg d
  rw [electronic,bosonic,(probes d g).1,(probes d g).2,pair_form]
  constructor
  · simp only [Nat.succ_eq_add_one,Nat.reduceAdd,dotProduct_cons,head_cons,mul_zero,tail_cons,
      mul_neg,neg_mul,dotProduct_of_isEmpty,add_zero,zero_add]
    rw [mul_comm (b g _) (a g _),hc]
    ring
  simp only [neg_mul,mul_neg,neg_sq,← sq,bottom]
  rw [ha,hb,mul_comm (b g _) (a g _),hc,center]
  have hp := P_pos hg d
  field_simp
  ring

end
end DFT.Lattice.Bridge.Polariton
