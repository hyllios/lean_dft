/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Natural.Convex

/-!
# Attainment of the ensemble functional

Inside either flat region interpolate two singlets of opposite
coherence at the same imbalance. Outside, a single singlet
already attains the lower bound.

## Main results

* `two_states` constructs an optimal ensemble with two real members.
* `ensemble_search` identifies the exact constrained search on the disk.
-/

namespace DFT.Lattice.Bridge.Natural

noncomputable section
open Real Matrix
open scoped ComplexConjugate

variable {x z : ℝ}

def blend (a b : State) (ha : a.unit) (hb : b.unit) (r : ℝ) (hr : 0 ≤ r) (hu : r ≤ 1) :
    Mix where
  n := 2
  w := ![r,1-r]
  pos i := by fin_cases i <;> simp [hr,hu]
  sum := by simp [Fin.sum_univ_two]
  state := ![a,b]
  norm i := by fin_cases i <;> first | exact ha | exact hb

lemma blend_avg {a b : State} {ha : a.unit} {hb : b.unit} {r : ℝ} {hr : 0 ≤ r} {hu : r ≤ 1}
    (f : State → ℝ) :
    (blend a b ha hb r hr hu).avg f = r*f a+(1-r)*f b := by
  change (∑ i : Fin 2, ![r,1-r] i * f (![a,b] i)) = _
  rw [Fin.sum_univ_two]
  rfl

def single (a : State) (ha : a.unit) := blend a a ha ha 1 zero_le_one le_rfl

lemma single_avg (a : State) (ha : a.unit) (f : State → ℝ) :
    (single a ha).avg f = f a := by rw [single,blend_avg]; ring

lemma edge_le (z : ℝ) : edge z ≤ 1 := by
  unfold edge
  nlinarith [sq_abs z,sq_nonneg (1-|z|)]

lemma contact (hr : R x z ≤ 1) (he : edge z ≤ R x z) :
    ensembleCost x z = pureCost x z := by
  refine le_antisymm ?_ (not_lt.mp fun h => ((gap_iff hr).mp h).2.not_ge he)
  obtain ⟨hs,hc⟩ := attained hr
  let m := single _ hs.1
  have hm : m.fits x z := by
    simpa only [m,Mix.fits,single_avg] using hs.2
  simpa only [m,single_avg,hc] using Mix.bound hm

lemma end_cost (he : R x z = edge z) :
    pureCost x z = |z| := by
  rw [← contact (he.trans_le (edge_le z)) he.ge,ensembleCost,ite_eq_left he.le]

theorem two_states (hr : R x z ≤ 1) :
    ∃ m : Mix, m.n = 2 ∧ m.fits x z ∧ m.avg State.cost = ensembleCost x z := by
  rcases lt_or_ge (R x z) (edge z) with he|he
  · let b := √(edge z-z^2)
    unfold R at he
    have hp : 0 < b := sqrt_pos.mpr (by nlinarith)
    have hb : b^2 = edge z-z^2 := sq_sqrt (by nlinarith)
    have hh : R b z = edge z := by unfold R; linarith
    have hn : R (-b) z = edge z := by unfold R; linarith
    obtain ⟨ha,hc⟩ := attained (hh.trans_le (edge_le z))
    obtain ⟨hd,hf⟩ := attained (hn.trans_le (edge_le z))
    let r := (x+b)/(2*b)
    have h₀ : 0 ≤ r := div_nonneg (by nlinarith) (by positivity)
    have h₁ : r ≤ 1 := (div_le_one (by positivity : 0 < 2*b)).mpr (by nlinarith)
    refine ⟨blend _ _ ha.1 hd.1 r h₀ h₁,rfl,⟨?_,?_,?_⟩,?_⟩
    · rw [blend_avg,ha.2.1,hd.2.1]
      unfold r
      field_simp
      ring
    · rw [blend_avg,ha.2.2.1,hd.2.2.1]
      ring
    · rw [blend_avg,ha.2.2.2,hd.2.2.2]
      ring
    · rw [blend_avg,hc,hf,end_cost hh,end_cost hn,ensembleCost,
        ite_eq_left (show R x z ≤ edge z from he.le)]
      ring
  obtain ⟨hs,hc⟩ := attained hr
  refine ⟨single _ hs.1,rfl,?_,?_⟩
  · simpa only [Mix.fits,single_avg] using hs.2
  · rw [single_avg,hc,contact hr he]

theorem ensemble_search (hr : R x z ≤ 1) :
    IsLeast {d : ℝ | ∃ m : Mix, m.fits x z ∧ m.avg State.cost = d} (ensembleCost x z) := by
  obtain ⟨m,_,hm,hc⟩ := two_states hr
  refine ⟨⟨m,hm,hc⟩,?_⟩
  rintro _ ⟨n,hn,rfl⟩
  exact Mix.bound hn

end

end DFT.Lattice.Bridge.Natural
