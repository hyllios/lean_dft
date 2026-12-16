/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Onsite.Amplitudes
import DFT.Lattice.Bridge.Onsite.Configurations

/-!
# Resolving the two local occupations by parity

Site charge minus one vanishes in the locally odd sector.
Only the two tables with even local occupation contribute.

## Main results

* `total_mass` partitions the norm over the four local parity sectors.
* `charge_A` and `charge_B` identify the diagonal data.
-/

namespace DFT.Lattice.Bridge.Onsite

noncomputable section
open Matrix QM.ManyBody PairedSites

variable (Ψ : Fock 4)

def evenEven : Table :=
  ⟨Ψ.ofLp ∅, Ψ.ofLp {2,3}, Ψ.ofLp {0,1}, Ψ.ofLp {0,1,2,3}⟩

def evenOdd : Table :=
  ⟨Ψ.ofLp {2}, Ψ.ofLp {3}, Ψ.ofLp {0,1,2}, Ψ.ofLp {0,1,3}⟩

def oddEven : Table :=
  ⟨Ψ.ofLp {0}, Ψ.ofLp {1}, Ψ.ofLp {0,2,3}, Ψ.ofLp {1,2,3}⟩

def oddOdd : Table :=
  ⟨Ψ.ofLp {0,2}, Ψ.ofLp {0,3}, Ψ.ofLp {1,2}, Ψ.ofLp {1,3}⟩

theorem total_mass (hu : ‖Ψ‖ = 1) :
    (evenEven Ψ).mass + (evenOdd Ψ).mass + (oddEven Ψ).mass + (oddOdd Ψ).mass = 1 := by
  have he := EuclideanSpace.norm_sq_eq Ψ
  rw [hu,one_pow,all_configs] at he
  simpa only [evenEven,evenOdd,oddEven,oddOdd,Table.mass,add_assoc] using he.symm

private lemma diag_entry (i : Fin 4) :
    rdm1 Ψ i i = ((∑ s, if i ∈ s then ‖Ψ.ofLp s‖^2 else 0 : ℝ) : ℂ) := by
  have he : rdm1 Ψ i i = star Ψ.ofLp ⬝ᵥ num i *ᵥ Ψ.ofLp := by
    rw [num, ← mulVec_mulVec, dotProduct_comm,rdm1,EuclideanSpace.inner_eq_star_dotProduct]
    rfl
  rw [he, dotProduct, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Pi.star_apply,num_mulVec]
  split
  · rw [one_mul,mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp

theorem charge_A (hu : ‖Ψ‖ = 1) :
    siteA Ψ = ((1 + (evenEven Ψ).delta + (evenOdd Ψ).delta : ℝ) : ℂ) := by
  rw [siteA,diag_entry,diag_entry,← Complex.ofReal_add]
  congr 1
  rw [← total_mass Ψ hu, all_configs, all_configs]
  norm_num [evenEven,evenOdd,oddEven,oddOdd,Table.mass,Table.delta]
  ring

theorem charge_B (hu : ‖Ψ‖ = 1) :
    siteB Ψ = ((1 + (evenEven Ψ).flip.delta + (oddEven Ψ).delta : ℝ) : ℂ) := by
  rw [siteB,diag_entry,diag_entry,← Complex.ofReal_add]
  congr 1
  rw [← total_mass Ψ hu, all_configs, all_configs]
  norm_num [evenEven,evenOdd,oddEven,oddOdd,Table.mass,Table.delta,Table.flip]
  ring

end

end DFT.Lattice.Bridge.Onsite
