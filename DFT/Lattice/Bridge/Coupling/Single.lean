/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Coupling.Onsite
import QM.ManyBody.RDM

/-!
# Vanishing of pair repulsions for a single particle

No configuration of size one contains two distinct spin modes.
The interaction therefore vanishes before taking the constrained
minimum, independently of the kinetic operator and density.

## Main results

* `single_costs` identifies the entire set of constrained energies.
-/

namespace DFT.Lattice.Bridge.Coupling

noncomputable section
open Matrix QM.ManyBody

variable {M : ℕ} {ψ : Fock M}

lemma no_pair (h : IsNState 1 ψ) {i j : Fin M} (hij : i ≠ j) :
    (num i * num j) *ᵥ ψ.ofLp = 0 := by
  funext u
  rw [← mulVec_mulVec,num_mulVec,num_mulVec]
  by_cases hc : u.card = 1
  · obtain ⟨k,rfl⟩ := Finset.card_eq_one.mp hc
    by_cases hi : i = k
    · subst k
      simp [hij.symm]
    simp [hi]
  simp [isNState_apply_eq_zero h hc]

def repulsion (U : ℝ) (M : ℕ) :=
  ∑ i : Fin M, (U : ℂ) • (num (upM i) * num (dnM i))

lemma free_action {φ : Fock (M + M)} (h : IsNState 1 φ) (U : ℝ) :
    repulsion U M *ᵥ φ.ofLp = 0 := by
  rw [repulsion,Matrix.sum_mulVec]
  exact Finset.sum_eq_zero fun i _ => by
    rw [Matrix.smul_mulVec,no_pair h (upM_ne_dnM i i),smul_zero]

def constrained (K : FockOp (M + M)) (P : Fock (M + M) → Prop) :=
  {e : ℝ | ∃ φ, IsNState 1 φ ∧ P φ ∧ (dotProduct (star φ.ofLp) (K *ᵥ φ.ofLp)).re = e}

theorem single_costs (T : FockOp (M + M)) (P : Fock (M + M) → Prop) (U : ℝ) :
    constrained (T + repulsion U M) P = constrained T P := by
  ext e
  constructor <;> rintro ⟨φ,hp,hq,he⟩
  · rw [add_mulVec,free_action hp,add_zero] at he
    exact ⟨φ,hp,hq,he⟩
  exact ⟨φ,hp,hq,by rw [add_mulVec,free_action hp,add_zero,he]⟩

end

end DFT.Lattice.Bridge.Coupling
