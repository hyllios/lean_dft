/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.HubbardDimer

/-!
# Six amplitudes of the two-electron Hubbard dimer

The mode order is left up, right up, left down, right down.
The opposite-spin block uses exactly the order of `hubD`.
Both parallel-spin states are annihilated by hopping and repulsion.

## Main results

* `energy_formula` reduces the Hamiltonian to two observables.
* `plucker` gives the complex Pfaffian identity on determinants.
-/

namespace DFT.Lattice.Bridge.SpinBreaking

noncomputable section
open Real Matrix HubbardDimer
open scoped ComplexConjugate
open DFT.Lattice.TDDFT

/-- Two doublons, two opposite-spin covalent amplitudes and two parallel ones. -/
structure Sector where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ
  p : ℂ
  q : ℂ

abbrev Spinor := Fin 4 → ℂ

def minor (u v : Spinor) (i j : Fin 4) := u i * v j - u j * v i

def wedge (u v : Spinor) : Sector :=
  ⟨minor u v 0 2, minor u v 1 3, minor u v 0 3, minor u v 1 2,
    minor u v 0 1, minor u v 2 3⟩

namespace Sector

variable (s : Sector)

def ionic := ‖s.a‖^2 + ‖s.b‖^2
def neutral := ‖s.c‖^2 + ‖s.d‖^2 + ‖s.p‖^2 + ‖s.q‖^2
def unit : Prop := s.ionic + s.neutral = 1
def determinant : Prop := s.unit ∧ ∃ u v, s = wedge u v

def left := 2*s.ionic - 2*‖s.b‖^2 + s.neutral
def right := 2*‖s.b‖^2 + s.neutral

/-- Twice the probability of the spin triplet. -/
def spin := ‖s.c-s.d‖^2 + 2*(‖s.p‖^2+‖s.q‖^2)

def bond := (conj (s.a+s.b)*(s.c+s.d)).re

def opposite : Fin 4 → ℂ := ![s.a,s.c,s.d,s.b]

def energy (t U : ℝ) :=
  (star s.opposite ⬝ᵥ ((hubD t U).map Complex.ofReal *ᵥ s.opposite)).re

theorem energy_formula (t U : ℝ) : s.energy t U = U*s.ionic - 2*t*s.bond := by
  simp [energy,opposite,hubD,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,
    Complex.mul_re,Complex.mul_im,ionic,bond,Complex.sq_norm,Complex.normSq_apply]
  ring

variable {s}

theorem plucker (hs : s.determinant) : s.c*s.d = s.a*s.b - s.p*s.q := by
  obtain ⟨_,u,v,rfl⟩ := hs
  simp only [wedge,minor]
  ring

end Sector

end

end DFT.Lattice.Bridge.SpinBreaking
