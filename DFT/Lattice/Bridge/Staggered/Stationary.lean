/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Staggered.Susceptibility
import DFT.Lattice.Bridge.Staggered.Thermal
import QM.Finite.FreeEnergyCoupling

/-!
# Stationarity in the static pairing approximation

Add the prescribed quadratic double-counting correction to the
actual Fock free energy. The field derivative is minus the
expectation of the staggered drive.

## Main results

* `free_deriv` uses the thermal state to evaluate the derivative.
* `stationary` gives the scalar gap equation.
-/

namespace DFT.Lattice.Bridge.Staggered

noncomputable section
open Matrix QM.ManyBody PairedSites Onsite
open scoped ComplexOrder
open QM.Finite

def landscape (β g l : ℝ) :=
  2*l^2/g + freeEnergy (line l) β - freeEnergy (line 0) β

variable {β : ℝ} (hb : 0 < β)

include hb in
lemma drive_trace (l : ℝ) :
    (gibbs (line l) β * (-drive)).trace.re = -4 * response β l := by
  have h := thermal_data hb l
  simp only [drive,Matrix.mul_neg,Matrix.mul_add,Matrix.mul_sub,trace_add,trace_sub,
    trace_neg,trace_adj h.density.1.isHermitian,h.pairLeft,h.pairRight]
  simp
  ring

include hb in
theorem free_deriv (l : ℝ) :
    HasDerivAt (fun x => freeEnergy (line x) β) (-4 * response β l) l := by
  let G := fun u : ℝ => freeEnergy (line l + (u : ℂ) • (-drive)) β
  have hh : (-drive).IsHermitian := by
    simp [drive,IsHermitian,add_comm pairA,add_comm pairB]
  have hk : HasDerivAt G (-4 * response β l) 0 := by
    have hz : partitionFn (line l + ((0 : ℝ) : ℂ) • (-drive)) β ≠ 0 := by
      simpa using (partitionFn_pos (line_herm l) β).ne'
    have h := (partitionFn_coupling_derivatives (line_herm l) hh β).1
    have hd : DifferentiableAt ℝ G 0 :=
      ((h.log hz).const_mul (-β⁻¹)).differentiableAt
    rw [← drive_trace hb,← freeEnergy_coupling_one (line_herm l) hh hb]
    exact hd.hasDerivAt
  have he : (fun x => freeEnergy (line x) β) = fun x => G (x-l) := by
    funext x
    have hm : line l + ((x-l : ℝ) : ℂ) • (-drive) = line x := by
      rw [line,line,Complex.ofReal_sub]
      module
    simp only [G,hm]
  rw [he]
  have hk' : HasDerivAt G (-4 * response β l) ((fun x => x-l) l) := by simpa using hk
  simpa only [Function.comp_def,mul_one] using
    hk'.comp (h := fun x => x-l) l ((hasDerivAt_id' l).sub_const l)

include hb in
theorem landscape_deriv (g l : ℝ) :
    HasDerivAt (landscape β g) (4*l/g - 4*response β l) l := by
  have h := (((((hasDerivAt_id' l).pow 2).const_mul 2).div_const g).add
    (free_deriv hb l)).sub_const (freeEnergy (line 0) β)
  convert h using 1
  · rfl
  push_cast
  ring

include hb in
theorem stationary {g : ℝ} (hg : 0 < g) (l : ℝ) :
    deriv (landscape β g) l = 0 ↔ feedback β g l = l := by
  rw [(landscape_deriv hb g l).deriv,feedback]
  field_simp
  constructor <;> intro h <;> linarith

end

end DFT.Lattice.Bridge.Staggered
