/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.SquareCooling.Modes

/-!
# Site charges of the six thermal modes

Each dispersive pair carries just one of the two density
differences. The two central modes have uniform densities.

## Main results

* `mode_charge` evaluates each normalized eigenvector.
* `average` reduces all four charges to two differences of weights.
-/

namespace DFT.Lattice.Bridge.SquareCooling

noncomputable section
open Real Matrix Filter Topology
open DFT.Lattice.HK DFT.Lattice.KohnSham.Thermal Square
open Ensemble.SquareGOK (radius radius_pos radius_sq)

variable {u a β : ℝ}

def profile (d f : ℝ) : Fin 4 → ℝ :=
  ![(1-d-f)/2,(1+d-f)/2,(1+d+f)/2,(1-d+f)/2]

def visible (u : ℝ) : Fin 6 → ℝ := ![u/radius u,0,0,0,0,-u/radius u]
def hidden (a : ℝ) : Fin 6 → ℝ := ![0,a/radius a,0,0,-a/radius a,0]

lemma rescale (u a : ℝ) (i : Fin 6) (j : Fin 4) :
    mass u a i * pop (basis u a i).ofLp j = pop (modes u a i) j := by
  rw [pop, pop, basis_apply,vector,WithLp.ofLp_smul,WithLp.ofLp_toLp,Finset.mul_sum]
  have hp := mass_pos u a i
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Pi.smul_apply,smul_eq_mul]
  field_simp
  rw [Real.sq_sqrt hp.le]

set_option maxHeartbeats 1400000 in -- heartbeats: Evaluate all 24 occupations and reduce the two possible square roots.
theorem mode_charge (u a : ℝ) (i : Fin 6) (j : Fin 4) :
    pop (basis u a i).ofLp j = profile (visible u i) (hidden a i) j := by
  apply mul_left_cancel₀ (mass_pos u a i).ne'
  rw [rescale]
  have hu := radius_pos u
  have ha := radius_pos a
  fin_cases i <;> fin_cases j <;>
    norm_num [mass,pop,profile,visible,hidden,modes,occ4,Fin.sum_univ_succ] <;>
    field_simp <;> ring_nf <;> simp only [radius_sq] <;> ring

lemma average (u a : ℝ) (p : Fin 6 → ℝ) (hn : ∑ j, p j = 1) (i : Fin 4) :
    ∑ j, p j * pop (basis u a j).ofLp i =
    profile (u / radius u * (p 0 - p 5)) (a / radius a * (p 1 - p 4)) i := by
  simp only [mode_charge,Fin.sum_univ_succ] at hn ⊢
  fin_cases i <;> norm_num [profile,visible,hidden] at hn ⊢ <;> linear_combination hn/2

end

end DFT.Lattice.Bridge.SquareCooling
