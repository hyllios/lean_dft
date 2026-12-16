/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.KohnSham.Transfer.Product

/-!
# Chemical equilibrium at fractional particle numbers

Fixing only the total mean admits arbitrary charge redistribution.
A prescribed pair of means remains optimal exactly when there is
one chemical potential supporting both fragment energies.

## Main results

* `equilibrium` gives the common support criterion.
-/

namespace DFT.Lattice.KohnSham.Transfer

noncomputable section
open Finset

variable {ι : Type*} [Fintype ι] {M N : ℕ} {a b μ ν e : ℝ}

variable {A : Data M} {B : Data N} {f : ℝ}

lemma singleton (n E : ι → ℝ) (i : ι) : E i ∈ Costs n E (n i) := by
  simpa using pair n E i i zero_le_one le_rfl (add_zero 1)

lemma together (ha : Tilt num A a e μ) (hb : Tilt num B b f μ) :
    Tilt count (sumE A B) (a+b) (e+f) μ := by
  intro k
  rw [count,sumE]
  linarith [ha k.1,hb k.2]

lemma equilibrium_at (he : e ∈ Costs num A a) (hf : f ∈ Costs num B b) :
    IsLeast (Costs count (sumE A B) (a+b)) (e+f) ↔
      ∃ μ, Tilt num A a e μ ∧ Tilt num B b f μ := by
  constructor
  · intro hm
    obtain ⟨μ,hh⟩ := support hm
    refine ⟨μ,fun i => ?_,fun j => ?_⟩
    · linarith [average_le hh (relax (product (singleton num A i) hf))]
    linarith [average_le hh (relax (product he (singleton num B j)))]
  rintro ⟨μ,ha,hb⟩
  refine ⟨relax (product he hf),fun c hc => ?_⟩
  simpa using average_le (together ha hb) hc

theorem equilibrium (A : Data M) (B : Data N) (ha : a ∈ Set.Icc (0 : ℝ) M)
    (hb : b ∈ Set.Icc (0 : ℝ) N) :
    IsLeast (Costs count (sumE A B) (a+b)) (numberEnsembleEnergy A a + numberEnsembleEnergy B b) ↔
      ∃ μ, Tilt num A a (numberEnsembleEnergy A a) μ ∧
        Tilt num B b (numberEnsembleEnergy B b) μ :=
  equilibrium_at (fragment A ha).1 (fragment B hb).1

end

end DFT.Lattice.KohnSham.Transfer
