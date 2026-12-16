/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.HardCore.Blocks

/-!
# Half-charge and pair readout on a spinful site

Each singly occupied state contributes half a pair to the mean
occupation and zero to the complex pair amplitude. The odd block
changes both the partition function and the local charge.

## Main results

* `One.readout_entries` gives the measured matrix entries.
* `One.equal_data` compares the two normalized Gibbs states.
-/

namespace DFT.Lattice.Bridge.HardCore
namespace One

noncomputable section
open Real Matrix QM.Finite

/-- Move half the total odd probability to each even diagonal entry. -/
def readout (ρ : Spin) : Local :=
  ρ.toBlocks₁₁ + (ρ.toBlocks₂₂.trace / 2) • (1 : Local)

lemma read_blocks (A B : Local) :
    readout (blocks A B) = A + (B.trace / 2) • (1 : Local) := by
  simp [readout, blocks]

theorem readout_entries (ρ : Spin) :
    readout ρ 1 1 = ρ (.inl 1) (.inl 1) +
      (ρ (.inr 0) (.inr 0) + ρ (.inr 1) (.inr 1))/2 ∧
    readout ρ 1 0 = ρ (.inl 1) (.inl 0) := by
  simp [readout, trace, Matrix.diag, Fin.sum_univ_two, toBlocks₁₁, toBlocks₂₂]

lemma hard_Z (p : Axis) (G β : ℝ) :
    partitionFn (hard p G) β = 1 + exp (-β*G) := by
  rw [partitionFn, weights_hard, trace_add, trace_smul, p.tr, p.q_tr]
  generalize exp (-β*G) = u
  simp

lemma spin_Z (p : Axis) (G β : ℝ) :
    partitionFn (spin p G) β = (1 + exp (-β*G))^2 := by
  rw [partitionFn, weights_spin, blocks_trace, trace_add, trace_smul, p.tr, p.q_tr,
    trace_smul, smul_eq_mul, smul_eq_mul, trace_one]
  generalize exp (-β*G) = u
  norm_num [sq]
  ring

lemma hard_gibbs (p : Axis) (G β : ℝ) :
    gibbs (hard p G) β =
      ((1 + ↑(exp (-β*G)) : ℂ)⁻¹) • (p.P + (↑(exp (-β*G)) : ℂ) • p.Q) := by
  rw [gibbs, weights_hard, hard_Z, Complex.ofReal_add, Complex.ofReal_one]

private lemma normalized (p : Axis) (u : ℂ) (hu : 1 + u ≠ 0) :
    readout (((1+u)^2)⁻¹ • blocks (p.P + u^2 • p.Q) (u • (1 : Local))) =
      (1+u)⁻¹ • (p.P + u • p.Q) := by
  rw [blocks_smul, read_blocks, trace_smul, trace_smul, trace_one]
  ext i j
  simp [Axis.Q, Matrix.one_apply]
  split <;> field_simp <;> ring

theorem equal_data (p : Axis) (G β : ℝ) :
    readout (gibbs (spin p G) β) = gibbs (hard p G) β := by
  rw [hard_gibbs, gibbs, weights_spin, spin_Z, Complex.ofReal_pow, Complex.ofReal_add,
    Complex.ofReal_one]
  apply normalized
  exact_mod_cast (by positivity : 1 + exp (-β*G) ≠ 0)

end
end One

end DFT.Lattice.Bridge.HardCore
