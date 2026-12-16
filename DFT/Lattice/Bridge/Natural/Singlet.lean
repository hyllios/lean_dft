/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Spin.HubbardCertificates
import DFT.Lattice.TDDFT.Frozen

/-!
# Dimer singlets and the one-spin reduced density matrix

Use the even doublon, covalent singlet and odd doublon in
that order. The three amplitudes may carry arbitrary phases.

## Main results

* `State.reduction` computes all entries of the one-spin matrix.
* `State.energy` evaluates the Hubbard interaction and the hopping.
-/

namespace DFT.Lattice.Bridge.Natural

noncomputable section
open Real Matrix
open scoped ComplexConjugate
open DFT.Lattice.TDDFT

structure State where
  u : ℂ
  v : ℂ
  w : ℂ

def innerR (a b : ℂ) := (conj a*b).re

def gamma (x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1+↑z)/2,(↑x+Complex.I*↑y)/2; (↑x-Complex.I*↑y)/2,(1-↑z)/2]

def R (x z : ℝ) := x^2+z^2

namespace State

variable (s : State)

def P := ‖s.u‖^2
def V := ‖s.v‖^2
def W := ‖s.w‖^2
def mass := s.P+s.V+s.W
def unit : Prop := s.mass = 1
def cost := s.P+s.W

def X := 2*innerR s.u s.v
def Z := 2*innerR s.u s.w
def Y := 2*(s.w*conj s.v).im

def fits (x z : ℝ) : Prop := s.unit ∧ s.X = x ∧ s.Y = 0 ∧ s.Z = z

def half : ℝ := √2/2

def coefficients : Matrix (Fin 2) (Fin 2) ℂ :=
  (half : ℂ) • !![s.u+s.w,s.v; s.v,s.u-s.w]

def vector : Fin 4 → ℂ :=
  ![s.coefficients 0 0,s.coefficients 0 1,s.coefficients 1 0,s.coefficients 1 1]

lemma half_sq : half^2 = 1/2 := by
  rw [half,div_pow,sq_sqrt (by norm_num)]
  norm_num

lemma mass_re :
    s.mass = s.u.re^2+s.u.im^2+(s.v.re^2+s.v.im^2)+(s.w.re^2+s.w.im^2) := by
  simp only [mass,P,V,W,Complex.sq_norm,Complex.normSq_apply]
  ring

set_option maxHeartbeats 600000 in -- heartbeats: four complex entries and the normalization
theorem reduction (hs : s.unit) :
    s.coefficients * s.coefficientsᴴ = gamma s.X s.Y s.Z := by
  unfold unit at hs
  rw [mass_re] at hs
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [coefficients,Matrix.mul_apply,Fin.sum_univ_two,gamma,X,Y,Z,innerR,
      Complex.mul_re,Complex.mul_im] <;> ring_nf <;>
    rw [half_sq] <;> linarith

theorem singlet : DFT.Lattice.Spin.PSD.map Complex.ofReal *ᵥ s.vector = s.vector := by
  ext i
  fin_cases i <;> norm_num [DFT.Lattice.Spin.PSD,vector,coefficients,
    Matrix.mulVec,dotProduct,Fin.sum_univ_four] <;> ring

set_option maxHeartbeats 800000 in -- heartbeats: expand the complex four-entry quadratic form
theorem energy (t U : ℝ) :
    (star s.vector ⬝ᵥ ((hubD t U).map Complex.ofReal *ᵥ s.vector)).re =
      U*s.cost-2*t*s.X := by
  norm_num [vector,coefficients,hubD,Matrix.mulVec,dotProduct,Fin.sum_univ_four,
    cost,P,W,Complex.sq_norm,Complex.normSq_apply,X,innerR,Complex.mul_re,Complex.mul_im]
  ring_nf
  rw [half_sq]
  ring

end State

end

end DFT.Lattice.Bridge.Natural
