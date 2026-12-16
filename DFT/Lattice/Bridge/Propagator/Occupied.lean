/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Propagator.Static
import QM.Green.Residue

/-!
# Occupied residues with coincident trial and interacting energies

Use a finite set of points on the negative real axis. The sum of
boundary residues is linear even when two contributions occur at the
same energy. This covers the static endpoint without a separate case.

## Main results

* `site_filling` gives one half per spin for the full model family.
* `trial_filling` evaluates the local trial occupation.
-/

namespace DFT.Lattice.Bridge.Propagator

noncomputable section
open Real Matrix QM.Green QM.Green.Dimer
open scoped InnerProductSpace
open Filter Topology

def Occupied (S : Finset ℝ) (F : ℂ → ℂ) (c : ℂ) : Prop :=
  Tendsto (fun η : ℝ => ∑ x ∈ S, Complex.I * η * F (x + Complex.I * η))
    (𝓝[>] 0) (𝓝 c)

variable {S : Finset ℝ} {a b : ℂ} {F G : ℂ → ℂ} {t r e : ℝ}

lemma Occupied.add (hf : Occupied S F a) (hg : Occupied S G b) :
    Occupied S (fun z => F z + G z) (a+b) := by
  simpa only [Occupied,mul_add,Finset.sum_add_distrib] using Tendsto.add hf hg

lemma Occupied.sub (hf : Occupied S F a) (hg : Occupied S G b) :
    Occupied S (fun z => F z - G z) (a-b) := by
  simpa only [Occupied,mul_sub,Finset.sum_sub_distrib] using Tendsto.sub hf hg

lemma Occupied.half (hf : Occupied S F a) :
    Occupied S (fun z => F z / 2) (a/2) := by
  simpa only [Occupied,← mul_div_assoc,Finset.sum_div] using Tendsto.div_const hf 2

lemma Occupied.change (hf : Occupied S F a) (h : ∀ z : ℂ, 0 < z.im → F z = G z) :
    Occupied S G a := by
  apply Tendsto.congr' _ hf
  filter_upwards [self_mem_nhdsWithin] with η (hp : 0 < η)
  exact Finset.sum_congr rfl fun x _ => by rw [h _ (by simpa using hp)]

lemma single_occupied (S : Finset ℝ) (x : ℝ) (a : ℂ) :
    Occupied S (fun z => a / (z-x)) (if x ∈ S then a else 0) := by
  have hh := tendsto_finsetSum S fun y _ => (tendsto_residue x y).mul_const a
  simpa [Occupied,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm,ite_mul] using hh

lemma occupied_lines (ht : 0 < t) (hr : 0 ≤ r) (he : |e| = t)
    (hs : ∀ x ∈ S, x < 0) (hm : e - radius t r ∈ S) :
    Occupied S (lines e (radius t r)) (strength e (radius t r)) := by
  have hn : e+radius t r ∉ S := by
    intro hh
    linarith [hs _ hh,radius_le ht hr,neg_le_abs e]
  have h := (single_occupied S (e-radius t r) (strength e (radius t r))).add
    (single_occupied S (e+radius t r) (strength (-e) (radius t r)))
  rw [ite_eq_left hm,ite_eq_right hn,add_zero] at h
  exact h

theorem site_filling (ht : 0 < t) (hr : 0 ≤ r)
    (hs : ∀ x ∈ S, x < 0) (hb : t - radius t r ∈ S) (ha : -t - radius t r ∈ S) :
    Occupied S (average t r) (1/2) := by
  have h := ((occupied_lines ht hr (abs_of_pos ht) hs hb).add
    (occupied_lines ht hr (by simp [abs_of_pos ht]) hs ha)).half
  have he := congrArg Complex.ofReal (occupation t r).1
  push_cast at he
  rw [he] at h
  exact h

theorem trial_filling (ht : 0 < t) (v : ℝ)
    (hs : ∀ x ∈ S, x < 0) (hm : -energy t v ∈ S) :
    Occupied S (trialG t v) (strength (-v/2) (energy t v)) := by
  have hn : energy t v ∉ S := fun h => (energy_pos ht v).not_ge (hs _ h).le
  have h := (single_occupied S (-energy t v) (strength (-v/2) (energy t v))).add
    (single_occupied S (energy t v) (strength (v/2) (energy t v)))
  rw [ite_eq_left hm, ite_eq_right hn, add_zero] at h
  exact h.change fun _ hz => (trial_lines ht v hz).symm

end

end DFT.Lattice.Bridge.Propagator
