/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.SpinBreaking.FieldSquare

/-!
# The unique minimizing ray in the staggered dimer

The equality conditions of the three active squares fix all
amplitudes in terms of one complex covalent coefficient.

## Main results

* `ground_iff` characterizes all complex ground states.
* `ground_exists` realizes a normalized representative.
-/

namespace DFT.Lattice.Bridge.SpinBreaking

noncomputable section
open Real Matrix HubbardDimer
open scoped ComplexConjugate

def fieldRay (t U h : ℝ) (z : ℂ) : Sector :=
  let a : ℂ := ionicRatio t U h
  let b : ℂ := tripletRatio t U h
  ⟨a*z,a*z,(1+b)*z,(1-b)*z,0,0⟩

lemma mix_positive (t U h : ℝ) : 0 < mixing t U h := by unfold mixing; positivity

lemma ray_mass (t U h : ℝ) (z : ℂ) :
    (fieldRay t U h z).ionic+(fieldRay t U h z).neutral = 2*mixing t U h*‖z‖^2 := by
  simp only [fieldRay,Sector.ionic,Sector.neutral,Complex.sq_norm,Complex.normSq_apply,mixing]
  simp [Complex.mul_re,Complex.mul_im]
  ring

lemma ray_vanish (t U h : ℝ) (z : ℂ) :
    (fieldRay t U h z).ionError (ionicRatio t U h) = 0 ∧
    (fieldRay t U h z).spinError (tripletRatio t U h) = 0 := by
  simp only [fieldRay,Sector.ionError,Sector.spinError]
  ring_nf
  simp

variable {t U h : ℝ} {s : Sector}

theorem field_bound (ht : 0 < t) (hu : 0 < U) (h : ℝ) (hs : s.unit) :
    -binding t U h ≤ s.biased t U h := by
  have hp := binding_pos ht hu h
  have hh := field_square ht hu h hs
  rw [← sub_nonneg,sub_neg_eq_add,hh]
  unfold Sector.ionError Sector.spinError
  positivity

theorem ground_iff (ht : 0 < t) (hu : 0 < U) (hs : s.unit) :
    s.biased t U h = -binding t U h ↔ ∃ z, s = fieldRay t U h z := by
  have hh := field_square ht hu h hs
  constructor
  · intro he
    have hp := binding_pos ht hu h
    have hi : 0 ≤ s.ionError (ionicRatio t U h) := by unfold Sector.ionError; positivity
    have hj : 0 ≤ s.spinError (tripletRatio t U h) := by unfold Sector.spinError; positivity
    have hv := (add_eq_zero_iff_of_nonneg (mul_nonneg (add_pos hu hp).le hi)
      (mul_nonneg hp.le hj)).mp (hh.symm.trans (by linarith))
    have ha := (mul_eq_zero.mp hv.1).resolve_left (add_pos hu hp).ne'
    have hb := (mul_eq_zero.mp hv.2).resolve_left hp.ne'
    unfold Sector.ionError at ha
    unfold Sector.spinError at hb
    have hz {x : ℂ} (h : ‖x‖^2 = 0) : x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h)
    have hc := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp ha
    have hd := (add_eq_zero_iff_of_nonneg (by positivity) (sq_nonneg _)).mp hb
    have hf := (add_eq_zero_iff_of_nonneg (by positivity) (sq_nonneg _)).mp hd.1
    have heq := sub_eq_zero.mp (hz (show ‖(s.c-s.d)-(tripletRatio t U h : ℂ)*(s.c+s.d)‖^2 = 0
      by linarith [hf.1]))
    refine ⟨(s.c+s.d)/2,?_⟩
    rw [show s = ⟨s.a,s.b,s.c,s.d,s.p,s.q⟩ from rfl,fieldRay]
    simp only [Sector.mk.injEq]
    exact ⟨by rw [sub_eq_zero.mp (hz hc.1)]; ring,by rw [sub_eq_zero.mp (hz hc.2)]; ring,
      by linear_combination heq/2,by linear_combination -heq/2,hz hf.2,hz hd.2⟩
  · rintro ⟨z,rfl⟩
    rw [(ray_vanish t U h z).1,(ray_vanish t U h z).2] at hh
    linarith

theorem ground_exists (ht : 0 < t) (hu : 0 < U) (h : ℝ) :
    ∃ s : Sector, s.unit ∧ s.biased t U h = -binding t U h := by
  let z : ℂ := ↑(√((2*mixing t U h)⁻¹))
  have hp := mix_positive t U h
  have hs : (fieldRay t U h z).unit := by
    rw [Sector.unit,ray_mass]
    rw [show ‖z‖ = √((2*mixing t U h)⁻¹) from Complex.norm_real _ |>.trans
      (Real.norm_of_nonneg (by positivity)),Real.sq_sqrt (by positivity)]
    exact mul_inv_cancel₀ (by positivity)
  exact ⟨_,hs,(ground_iff ht hu hs).mpr ⟨z,rfl⟩⟩

end

end DFT.Lattice.Bridge.SpinBreaking
