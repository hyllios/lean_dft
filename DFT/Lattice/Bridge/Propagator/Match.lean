/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Propagator.Occupied

/-!
# Static matching with and without a frequency grid

The exact equation sums occupied residues of the propagator difference.
The discrete equation samples its even part along the imaginary axis.
The two equations have the same unique zero in the fixed gauge.

## Main results

* `matching` solves the occupied-residue equation.
* `grid_matching` solves every strictly positively weighted paired grid.
-/

namespace DFT.Lattice.Bridge.Propagator

noncomputable section
open Real Matrix QM.Green QM.Green.Dimer
open scoped InnerProductSpace
open Filter Topology

def below (t r v : ℝ) : Finset ℝ :=
  {t - radius t r, -t - radius t r, -energy t v}

variable {t r v : ℝ}

theorem density_error (ht : 0 < t) (hr : 0 ≤ r) (v : ℝ) :
    Occupied (below t r v) (correction t r v) ((v : ℂ)/(2*energy t v)) := by
  have hs : ∀ x ∈ below t r v, x < 0 := by
    intro x hx
    simp only [below,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> linarith [radius_le ht hr,energy_pos ht v]
  have h := (site_filling ht hr hs (by simp [below]) (by simp [below])).sub
    (trial_filling ht v hs (by simp [below]))
  have he : 1/2 - (strength (-v/2) (energy t v) : ℂ) = (v : ℂ)/(2*energy t v) := by
    unfold strength
    push_cast
    ring
  rw [he] at h
  exact h

theorem matching (ht : 0 < t) (hr : 0 ≤ r) :
    Occupied (below t r v) (correction t r v) 0 ↔ v = 0 := by
  constructor
  · intro hm
    have hn : (energy t v : ℂ) ≠ 0 := by exact_mod_cast (energy_pos ht v).ne'
    have hz := tendsto_nhds_unique (density_error ht hr v) hm
    simpa [div_eq_zero_iff,hn] using hz
  · rintro rfl
    simpa using density_error ht hr 0

lemma reflected (e R : ℝ) (z : ℂ) : lines e R (-z) = -lines (-e) R z := by
  rw [lines,lines,neg_neg]
  push_cast
  rw [show -z-((e : ℂ)-R) = -(z-(-e+R)) by ring,
      show -z-((e : ℂ)+R) = -(z-(-e-R)) by ring,div_neg,div_neg]
  ring

theorem paired (t r v ω : ℝ) :
    correction t r v (Complex.I*ω)+correction t r v (-(Complex.I*ω)) =
      ((2*v/(ω^2+t^2+v^2) : ℝ) : ℂ) := by
  rw [correction,correction,average,average,reflected,reflected,neg_neg,trialG,trialG]
  push_cast
  rw [neg_sq,mul_pow,Complex.I_sq,
    show -1*(ω : ℂ)^2-((t : ℂ)^2+v^2) = -((ω : ℂ)^2+t^2+v^2) by ring,div_neg,div_neg]
  ring

def grid {ι : Type*} [Fintype ι] (t r v : ℝ) (ω w : ι → ℝ) :=
  ∑ i, w i * (correction t r v (Complex.I*ω i) +
    correction t r v (-(Complex.I*ω i))).re

theorem grid_matching {ι : Type*} [Fintype ι] [Nonempty ι]
    (ht : 0 < t) (r v : ℝ) (ω w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    grid t r v ω w = 0 ↔ v = 0 := by
  let c := fun i => w i * (2/((ω i)^2+t^2+v^2))
  have hp : 0 < ∑ i, c i := by
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro i _
    exact mul_pos (hw i) (by positivity)
  have he : grid t r v ω w = (∑ i, c i)*v := by
    rw [grid,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [paired,Complex.ofReal_re]
    dsimp [c]
    ring
  rw [he,mul_eq_zero]
  simp [hp.ne']

end

end DFT.Lattice.Bridge.Propagator
