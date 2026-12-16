/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Staggered.Drive
import DFT.Lattice.Bridge.Staggered.Source

/-!
# Factoring the Gibbs state near the crossing

Remove a scalar shift, then separate a Boltzmann factor for
the fixed endpoint from one for the scaled source deviation.

## Main results

* `reweight` factors the Gibbs density at every positive temperature.
* `source_factor` gives the finite limiting source factor.
-/

namespace DFT.Lattice.Bridge.Staggered

noncomputable section
open Matrix QM.ManyBody PairedSites Onsite
open scoped ComplexOrder
open QM.Finite Filter Topology
open scoped Matrix.Norms.L2Operator

def factor (l β : ℝ) :=
  boltzmann drive (-(β*(l-1))) * boltzmann (shifted 1) β

lemma line_shift (l : ℝ) : line l + (2 : ℂ) • (1 : Op) =
    shifted 1 - ((l : ℂ) - 1) • drive := by
  rw [line,endpoint]
  module

lemma shift_herm (l : ℝ) : (line l + (2 : ℂ) • (1 : Op)).IsHermitian :=
  (line_herm l).add (isHermitian_one.smul (by simp [IsSelfAdjoint]))

theorem factor_eq (l β : ℝ) :
    factor l β = boltzmann (line l + (2 : ℂ) • (1 : Op)) β := by
  rw [factor,boltzmann_eq_exp drive_herm,boltzmann_eq_exp (shifted_hermitian 1),
    boltzmann_eq_exp (shift_herm l),line_shift,
    ← Matrix.exp_add_of_commute _ _ ((commute_drive.smul_left _).smul_right _)]
  apply congrArg (NormedSpace.exp : Op → Op)
  push_cast
  module

theorem reweight (l : ℝ) {β : ℝ} (hb : 0 < β) :
    gibbs (line l) β = (factor l β).trace⁻¹ • factor l β := by
  rw [factor_eq,trace_boltzmann (shift_herm l)]
  change gibbs (line l) β = gibbs (line l + (2 : ℂ) • (1 : Op)) β
  apply gibbs_eq_of_response_eq (line_herm l) (shift_herm l) hb
  rw [show line l - (line l + (2 : ℂ) • (1 : Op)) = -(2 : ℂ) • (1 : Op) by module]
  simp only [Matrix.mul_smul,Matrix.mul_one,trace_smul,trace_gibbs (line_herm l),
    trace_gibbs (shift_herm l)]

def bias (r : ℝ) := Real.log (2*r/(1-2*r))

theorem source_factor {r : ℝ} (hr : 0 < r) (hs : r < 1 / 2) :
    Tendsto (fun β => boltzmann drive (-(β*(strength r β-1)))) atTop
      (𝓝 (boltzmann drive (-bias r))) := by
  have hc : Continuous (boltzmann drive) := by
    have hexp : Continuous (NormedSpace.exp : Op → Op) :=
      continuous_iff_continuousAt.2 fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).continuousAt
    change Continuous (fun t => boltzmann drive t)
    simp_rw [boltzmann_eq_exp drive_herm]
    exact hexp.comp (show Continuous (fun t : ℝ => ((-t : ℝ) : ℂ) • drive) by fun_prop)
  exact (hc.tendsto _).comp (cooling hr hs).2.neg

end

end DFT.Lattice.Bridge.Staggered
