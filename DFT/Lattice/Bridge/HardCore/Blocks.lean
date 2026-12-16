/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.HardCore.Axis
import QM.Finite.Gibbs

/-!
# Even and odd onsite Hamiltonians

Use the order empty, doubly occupied in the even block and up, down
in the odd block. The scalar shift of the Hamiltonian is chosen so
the lowest energy is zero. Compute the Gibbs weights by applying
functional calculus to the three spectral projections.

## Main results

* `One.sectors` identifies the three excitation energies.
* `One.weights_hard` and `One.weights_spin` give both Boltzmann matrices.
-/

namespace DFT.Lattice.Bridge.HardCore
namespace One

noncomputable section
open Real Matrix QM.Finite

abbrev Spin := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ

def blocks (A B : Local) : Spin := fromBlocks A 0 0 B

lemma blocks_add (A B C D : Local) :
    blocks A B + blocks C D = blocks (A+C) (B+D) := by
  simp [blocks, fromBlocks_add]

lemma blocks_smul (c : ℂ) (A B : Local) : c • blocks A B = blocks (c • A) (c • B) := by
  simp [blocks, fromBlocks_smul]

lemma blocks_mul (A B C D : Local) :
    blocks A B * blocks C D = blocks (A*C) (B*D) := by
  simp [blocks, fromBlocks_multiply]

lemma blocks_trace (A B : Local) : (blocks A B).trace = A.trace + B.trace := by
  simp [trace, Matrix.diag, blocks, Fintype.sum_sum_type]

def hard (p : Axis) (G : ℝ) : Local := (G : ℂ) • p.Q

def spin (p : Axis) (G : ℝ) : Spin :=
  blocks (hard p (2*G)) ((G : ℂ) • (1 : Local))

lemma hard_herm (p : Axis) (G : ℝ) : (hard p G).IsHermitian := by
  rw [IsHermitian, hard, conjTranspose_smul, p.q_herm.eq]
  simp

lemma spin_herm (p : Axis) (G : ℝ) : (spin p G).IsHermitian := by
  rw [IsHermitian, spin, blocks, fromBlocks_conjTranspose, (hard_herm _ _).eq]
  simp [conjTranspose_smul]

lemma hard_eigen (p : Axis) (G : ℝ) :
    hard p G * p.P = (0 : ℂ) • p.P ∧ hard p G * p.Q = (G : ℂ) • p.Q := by
  simp [hard, p.qp, p.q_idem]

theorem sectors (p : Axis) (G : ℝ) :
    spin p G * blocks p.P 0 = (0 : ℂ) • blocks p.P 0 ∧
    spin p G * blocks p.Q 0 = ((2*G : ℝ) : ℂ) • blocks p.Q 0 ∧
    spin p G * blocks 0 1 = (G : ℂ) • blocks 0 1 := by
  simp only [spin, blocks_mul, blocks_smul, (hard_eigen p _).1, (hard_eigen p _).2,
    Matrix.mul_zero, Matrix.mul_one, smul_zero, and_self]

private lemma factor {ι : Type} [Fintype ι] [DecidableEq ι]
    {A P : Matrix ι ι ℂ} {E : ℝ} (h : A.IsHermitian) (he : A * P = (E : ℂ) • P)
    (β : ℝ) : boltzmann A β * P = (↑(exp (-β*E)) : ℂ) • P := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [← mulVec_mulVec, smul_mulVec]
  exact h.cfc_mulVec_of_mulVec_eq (E := E) (by rw [mulVec_mulVec,he,smul_mulVec]; rfl) _

theorem weights_hard (p : Axis) (G β : ℝ) :
    boltzmann (hard p G) β = p.P + (↑(exp (-β*G)) : ℂ) • p.Q := by
  have hp := factor (P := p.P) (E := 0) (hard_herm p G) (by simpa using (hard_eigen p G).1) β
  have hq := factor (hard_herm p G) (hard_eigen p G).2 β
  have he : p.P + p.Q = 1 := by rw [Axis.Q, add_sub_cancel]
  have hr := congrArg (fun A => boltzmann (hard p G) β * A) he
  simp only [Matrix.mul_add, hp, hq, Matrix.mul_one] at hr
  simpa using hr.symm

theorem weights_spin (p : Axis) (G β : ℝ) :
    boltzmann (spin p G) β =
      blocks (p.P + (↑(exp (-β*G)) : ℂ)^2 • p.Q) ((↑(exp (-β*G)) : ℂ) • (1 : Local)) := by
  obtain ⟨hl,hu,ho⟩ := sectors p G
  have hp := factor (P := blocks p.P 0) (E := 0) (spin_herm p G) (by simpa using hl) β
  have hq := factor (spin_herm p G) hu β
  have hi := factor (spin_herm p G) ho β
  have he : blocks p.P 0 + blocks p.Q 0 + blocks 0 1 = 1 := by
    rw [blocks_add, blocks_add, Axis.Q, add_sub_cancel, add_zero, add_zero, zero_add]
    exact fromBlocks_one
  have hr := congrArg (fun A => boltzmann (spin p G) β * A) he
  have hx : exp (-β*(2*G)) = exp (-β*G)^2 := by
    rw [show -β*(2*G) = -β*G + -β*G by ring, exp_add, sq]
  simp only [Matrix.mul_add, hp, hq, hi, Matrix.mul_one, hx] at hr
  simpa [blocks_smul, blocks_add] using hr.symm

end
end One

end DFT.Lattice.Bridge.HardCore
