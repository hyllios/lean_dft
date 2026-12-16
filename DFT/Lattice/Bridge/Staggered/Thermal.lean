/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Staggered.Blocks
import DFT.Lattice.Bridge.Staggered.Sectors

/-!
# Thermal data on the staggered source line

Every onsite normal occupation is one half. The two pair
amplitudes have opposite signs at every temperature.

## Main results

* `thermal_density` computes all normal and anomalous entries.
* `thermal_data` extracts the fixed-hopping density map.
-/

namespace DFT.Lattice.Bridge.Staggered

noncomputable section
open Matrix QM.ManyBody PairedSites Onsite
open scoped ComplexOrder
open Nambu QM.Finite
open scoped Matrix.Norms.L2Operator

variable {β : ℝ} (hb : 0 < β) (l : ℝ)

include hb in
theorem thermal_density :
    generalizedRDM (gibbs (line l) β) =
      (1/2 : ℂ) • (1 : Doubled) + (coherence β l : ℂ) • X - (response β l : ℂ) • Y := by
  rw [thermal_matrix hb (line_herm l) (line_quad l),line_generator]
  apply two_signs involutions.1 involutions.2.1 involutions.2.2
  rw [← line_generator]
  exact (hermitian_commute (line_herm l) (line_quad l) hb).1

include hb in
theorem thermal_data : Fit (gibbs (line l) β) (response β l) := by
  let ρ := gibbs (line l) β
  have hn (i : Fin 4) : (ρ * num i).trace = 1/2 := by
    have he : (ρ * num i).trace = generalizedRDM ρ (.inl i) (.inl i) := by
      simp only [generalizedRDM,doubledField,Sum.elim_inl,num,ann,conjTranspose_conjTranspose]
    rw [he]
    unfold ρ
    rw [thermal_density hb]
    fin_cases i <;> norm_num [X,Y,swapSites,Onsite.normal]
  refine ⟨⟨(gibbs_posDef (line_herm l) β).posSemidef,trace_gibbs (line_herm l) β⟩,
    ?_,?_,?_,?_⟩
  · change (ρ * countA).trace = _
    rw [countA,Matrix.mul_add,trace_add,hn,hn]
    norm_num
  · change (ρ * countB).trace = _
    rw [countB,Matrix.mul_add,trace_add,hn,hn]
    norm_num
  · change generalizedRDM (gibbs (line l) β) (.inr 1) (.inl 0) = _
    rw [thermal_density hb]
    norm_num [X,Y,stagger,anomalous,Matrix.one_apply]
  change generalizedRDM (gibbs (line l) β) (.inr 3) (.inl 2) = _
  rw [thermal_density hb]
  norm_num [X,Y,stagger,anomalous,Matrix.one_apply]

end

end DFT.Lattice.Bridge.Staggered
