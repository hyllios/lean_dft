/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Spin

/-!
# From hard-core occupations to paired spin configurations

Use the all-up then all-down ordering of the spin modes. Moving each
down spin through subsequent up spins costs one sign per pair of sites.
The embedding therefore carries a sign depending on the pair number.

## Main results

* `isometry` gives the left inverse on all hard-core configurations.
* `projector` identifies the range with the purely paired subspace.
-/

namespace DFT.Lattice.Bridge.HardCore

noncomputable section
open Matrix QM.ManyBody Finset

abbrev Config (L : ℕ) := Finset (Fin L)
abbrev Inclusion (L : ℕ) := Matrix (Config (L + L)) (Config L) ℂ

variable {L : ℕ}

def phase (n : ℕ) : ℂ := (-1) ^ n.choose 2

lemma phase_step (n : ℕ) : phase (n+1) = (-1)^n * phase n := by
  simp [phase, Nat.choose_succ_succ, pow_add]

lemma phase_unit (n : ℕ) : star (phase n) * phase n = 1 := by
  simp [phase, ← mul_pow]

def embed (L : ℕ) : Inclusion L :=
  Matrix.of fun w u => if w = spinConf u u then phase u.card else 0

def paired (L : ℕ) : FockOp (L + L) :=
  diagonal fun w => if upPart w = dnPart w then 1 else 0

lemma column (u : Config L) :
    embed L *ᵥ Pi.single u 1 = phase u.card • Pi.single (spinConf u u) 1 := by
  ext w
  simp [embed, Pi.single_apply]

lemma adjoint_column (u v : Config L) :
    (embed L)ᴴ *ᵥ Pi.single (spinConf u v) 1 =
      if u = v then star (phase u.card) • Pi.single u 1 else 0 := by
  ext w
  by_cases h : u = v
  · subst v
    simp [embed, spinConf_inj, Pi.single_apply, eq_comm]
    split <;> simp_all
  · have hn : ¬ (u = w ∧ v = w) := by rintro ⟨rfl,rfl⟩; contradiction
    simp [embed, spinConf_inj, hn, h]

theorem isometry (L : ℕ) : (embed L)ᴴ * embed L = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro u
  rw [← mulVec_mulVec, column, mulVec_smul, adjoint_column, ite_eq_left rfl,
    smul_smul, mul_comm, phase_unit, one_smul, one_mulVec]

theorem projector (L : ℕ) : embed L * (embed L)ᴴ = paired L := by
  apply Matrix.ext_of_mulVec_single
  intro w
  obtain ⟨u,v,rfl⟩ : ∃ u v, spinConf u v = w := ⟨_,_,spinConf_parts w⟩
  rw [← mulVec_mulVec, adjoint_column, paired, diagonal_mulVec_single]
  by_cases h : u = v
  · subst v
    rw [ite_eq_left rfl, mulVec_smul, column, smul_smul, phase_unit]
    simp
  · simp [h]

end

end DFT.Lattice.Bridge.HardCore
