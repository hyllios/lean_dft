/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Flux.Tree

/-!
# Loop phases classify link gauges

Parallel transport on each fundamental loop determines the
corresponding chord phase in the tree gauge.

## Main results

* `gauge_iff` characterizes equivalence modulo integral turns.
-/

namespace QM.Finite.Flux

noncomputable section
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {A B : Matrix V V ℝ}

lemma same_walk (h : ∀ ⦃u v⦄, G.Adj u v → Circle.exp (A v u) = Circle.exp (B v u))
    {s t : V} (p : G.Walk s t) : peierlsWalkPhase A p = peierlsWalkPhase B p := by
  induction p with
  | nil => rfl
  | @cons u v w e p ih =>
    change Circle.exp (A v u) * peierlsWalkPhase A p =
      Circle.exp (B v u) * peierlsWalkPhase B p
    rw [h e, ih]

theorem gauge_iff (hg : G.Connected)
    (ha : ∀ ⦃u v⦄, G.Adj u v → A u v = -A v u)
    (hb : ∀ ⦃u v⦄, G.Adj u v → B u v = -B v u) :
    (∃ χ : V → ℝ, ∀ ⦃u v⦄, G.Adj u v →
      Circle.exp (gaugeShift A χ v u) = Circle.exp (B v u)) ↔
    ∀ s, ∀ p : G.Walk s s, peierlsWalkPhase A p = peierlsWalkPhase B p := by
  constructor
  · rintro ⟨χ,hχ⟩ s p
    rw [← peierlsLoopPhase_gauge A χ p, same_walk hχ]
  intro hl
  obtain ⟨T,ht,hT⟩ := hg.exists_isTree_le
  obtain ⟨χ,hχ⟩ := tree_gauge hT (A := A) (fun _ _ h => ha (ht h))
  obtain ⟨η,hη⟩ := tree_gauge hT (A := B) (fun _ _ h => hb (ht h))
  refine ⟨χ - η, ?_⟩
  intro u v e
  obtain ⟨p,_⟩ := hT.existsUnique_path v u
  have he := hl u (Walk.cons e (p.map (Hom.ofLE ht)))
  rw [peierlsWalkPhase_eq_exp, peierlsWalkPhase_eq_exp,
    ← chord hχ ht e p, ← chord hη ht e p] at he
  have hid : gaugeShift A (χ - η) v u = gaugeShift A χ v u - (η v - η u) := by
    simp only [gaugeShift, Pi.sub_apply]
    ring
  rw [hid, Circle.exp_sub, he, gaugeShift, Circle.exp_add, mul_div_cancel_right]

end

end QM.Finite.Flux
