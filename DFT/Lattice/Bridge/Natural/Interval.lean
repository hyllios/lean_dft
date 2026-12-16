/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Natural.Range

/-!
# Ensemble interval by adjoining a maximizing singlet

Allow the mean cost to rise from the ensemble minimum while
keeping the full matrix fixed. The upper endpoint always
has a pure representative.

## Main results

* `ensemble_range` characterizes all attainable mean double occupations.
-/

namespace DFT.Lattice.Bridge.Natural

noncomputable section
open Real Matrix
open scoped ComplexConjugate

variable {x y z p d : ℝ}

namespace Mix

variable (m : Mix) (s : State) (hs : s.unit) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)

def prepend (hs : s.unit) (ht : t ∈ Set.Icc (0 : ℝ) 1) : Mix where
  n := m.n + 1
  w := Fin.cons t (fun i => (1 - t) * m.w i)
  pos i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ht.1
    simpa only [Fin.cons_succ] using mul_nonneg (sub_nonneg.mpr ht.2) (m.pos j)
  sum := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum, m.sum]
    ring
  state := Fin.cons s m.state
  norm i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hs
    simpa only [Fin.cons_succ] using m.norm j

lemma prepend_avg (f : State → ℝ) :
    (m.prepend s t hs ht).avg f = t * f s + (1 - t) * m.avg f := by
  change (∑ i : Fin (m.n + 1), Fin.cons (α := fun _ => ℝ) t
    (fun j => (1 - t) * m.w j) i * f (Fin.cons (α := fun _ => State) s m.state i)) = _
  rw [Fin.sum_univ_succ]
  simp only [avg, Fin.cons_zero, Fin.cons_succ, mul_assoc, ← Finset.mul_sum]

end Mix

theorem high_attained (hr : R x z ≤ 1) :
    ∃ s : State, s.fits x z ∧ s.cost = highCost x z := by
  obtain ⟨hs,hc⟩ := attained hr
  exact (pure_range hr).mpr ⟨hc.symm.trans_le (State.ceiling hs), le_rfl⟩

theorem ensemble_range (hr : R x z ≤ 1) :
    (∃ m : Mix, m.fits x z ∧ m.avg State.cost = d) ↔
      d ∈ Set.Icc (ensembleCost x z) (highCost x z) := by
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨Mix.bound hm, Mix.ceiling hm⟩
  intro hd
  obtain ⟨m, hm, hc⟩ := (ensemble_search hr).1
  obtain ⟨s, hs, he⟩ := high_attained hr
  let f := fun t : ℝ => t * highCost x z + (1 - t) * ensembleCost x z
  have hh : ContinuousOn f (Set.Icc (0 : ℝ) 1) := by unfold f; fun_prop
  obtain ⟨t, ht, htd⟩ := intermediate_value_Icc zero_le_one hh
    (show d ∈ Set.Icc (f 0) (f 1) by simpa [f] using hd)
  refine ⟨m.prepend s t hs.1 ht, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Mix.prepend_avg, hs.2.1, hm.1]
    ring
  · rw [Mix.prepend_avg, hs.2.2.1, hm.2.1]
    ring
  · rw [Mix.prepend_avg, hs.2.2.2, hm.2.2]
    ring
  rw [Mix.prepend_avg, he, hc]
  exact htd

end

end DFT.Lattice.Bridge.Natural
