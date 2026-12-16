/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Natural.Pure

/-!
# Natural orbitals and the pair phase

Use complementary rank-one projectors on the one-particle space.
The singlet is specified by two complex coefficients multiplying
these projectors. Their relative phase affects double occupation.

## Main results

* `projectors` verifies the two orbitals through their projectors.
* `orbital_data` computes the reduced matrix independently of the phases.
* `phase_cost` gives the remaining dependence on relative phase.
-/

namespace DFT.Lattice.Bridge.Natural

noncomputable section
open Real Matrix
open scoped ComplexConjugate
open State

def plus (s c : ℝ) := gamma s 0 c

def minus (s c : ℝ) := gamma (-s) 0 (-c)

variable {s c : ℝ}

theorem projectors (h : s ^ 2 + c ^ 2 = 1) :
    (plus s c).IsHermitian ∧ (plus s c).trace = 1 ∧
    plus s c + minus s c = 1 ∧ plus s c * minus s c = 0 := by
  have he : (s : ℂ)^2+(c : ℂ)^2 = 1 := by exact_mod_cast h
  refine ⟨?_,?_,?_,?_⟩
  · rw [IsHermitian]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [plus,gamma]
  · simp [plus,gamma,trace,Fin.sum_univ_two]
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [plus,minus,gamma,Matrix.one_apply] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [plus,minus,gamma,Matrix.mul_apply,Fin.sum_univ_two] <;>
      first | ring1 | linear_combination -he/4

def pair (s c : ℝ) (A B : ℂ) : State :=
  ⟨half*(A+B), (↑(half*s) : ℂ)*(A-B), (↑(half*c) : ℂ)*(A-B)⟩

lemma pair_coefficients (s c : ℝ) (A B : ℂ) :
    (pair s c A B).coefficients = A • plus s c + B • minus s c := by
  have hh : (half : ℂ)^2 = 1/2 := by
    rw [← Complex.ofReal_pow,half_sq]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [coefficients,pair,plus,minus,gamma] <;> ring_nf <;> rw [hh] <;> ring

lemma pair_weights (s c : ℝ) (A B : ℂ) :
    (pair s c A B).P = ‖A+B‖^2/2 ∧
    (pair s c A B).V = s^2*‖A-B‖^2/2 ∧
    (pair s c A B).W = c^2*‖A-B‖^2/2 := by
  simp only [pair,P,V,W,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,half_sq]
  exact ⟨by ring,by ring,by ring⟩

variable {A B : ℂ}

lemma pair_unit (h : s ^ 2 + c ^ 2 = 1) (hn : ‖A‖ ^ 2 + ‖B‖ ^ 2 = 1) :
    (pair s c A B).unit := by
  obtain ⟨hp,hv,hw⟩ := pair_weights s c A B
  have he : ‖A+B‖^2 + ‖A-B‖^2 = 2 := by
    rw [← mul_one (2 : ℝ),← hn]
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im]
    ring
  rw [unit,mass,hp,hv,hw]
  linear_combination he/2 + ‖A-B‖^2/2*h

theorem orbital_data (h : s ^ 2 + c ^ 2 = 1) (hn : ‖A‖ ^ 2 + ‖B‖ ^ 2 = 1) :
    let r := ‖A‖^2-‖B‖^2
    (pair s c A B).fits (s*r) (c*r) := by
  refine ⟨pair_unit h hn,?_,?_,?_⟩ <;>
    simp only [X,Y,Z,pair,innerR,Complex.sq_norm,Complex.normSq_apply,
      Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
      Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.ofReal_re,Complex.ofReal_im] <;>
    ring_nf <;> rw [half_sq] <;> ring

theorem phase_cost (h : s ^ 2 + c ^ 2 = 1) (hn : ‖A‖ ^ 2 + ‖B‖ ^ 2 = 1) :
    (pair s c A B).cost = 1-s^2*‖A-B‖^2/2 := by
  have he := pair_unit h hn
  rw [unit,mass,(pair_weights s c A B).2.1] at he
  unfold cost
  linarith

end

end DFT.Lattice.Bridge.Natural
