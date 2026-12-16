/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.ThermalDimer.Reconstruction

/-!
# Thermal representability on the dimer

The reservoir fills the whole open square of site occupations.
Restrict to unit total charge and change inverse temperature to
recover the one-particle canonical inverse.

## Main results

* `grand_iff` characterizes all uniquely representable pairs.
* `bias_iff` treats the common scalar-free inversion problem.
-/

namespace DFT.Lattice.Bridge.ThermalDimer

noncomputable section
open Real Filter Topology Propagator QM.Finite.Bands.Response

variable {t v a β n x d : ℝ}

theorem grand_iff (hb : 0 < β) (ht : 0 < t) (n x : ℝ) :
    (∃! y : ℝ × ℝ, number β t y.1 y.2 = n ∧ moment β t y.1 y.2 = x) ↔
      |x| < cap n := by
  constructor
  · rintro ⟨⟨a,v⟩,⟨rfl,rfl⟩,_⟩
    exact (split_bounds hb ht a v).1.trans (split_bounds hb ht a v).2
  intro hx
  obtain ⟨d,⟨hd,he⟩,hu⟩ := solve hb ht hx
  refine ⟨recover β t n x d,backward hb ht hd he,?_⟩
  rintro ⟨a,v⟩ ⟨rfl,rfl⟩
  have hh := forward hb ht a v
  rw [← hu _ ⟨split_bounds hb ht a v,hh.1⟩]
  exact hh.2.symm

lemma unit_equiv (hb : 0 < β) (t x : ℝ) :
    (∃! y : ℝ × ℝ, number β t y.1 y.2 = 1 ∧ moment β t y.1 y.2 = x) ↔
      ∃! v, Mixing.output t (fun r => tanh (β/2*r)) v = x := by
  constructor
  · rintro ⟨⟨a,v⟩,⟨hn,hx⟩,hu⟩
    have ha : a = 0 := (unit_iff hb t a v).mp hn
    subst a
    refine ⟨v,(unit_moment β t v).symm.trans hx,fun u he => ?_⟩
    exact congrArg Prod.snd (hu (0,u) ⟨(unit_iff hb t 0 u).mpr rfl,(unit_moment β t u).trans he⟩)
  rintro ⟨v,hv,hu⟩
  refine ⟨(0,v),⟨(unit_iff hb t 0 v).mpr rfl,(unit_moment β t v).trans hv⟩,?_⟩
  rintro ⟨a,u⟩ ⟨hn,hx⟩
  have ha : a = 0 := (unit_iff hb t a u).mp hn
  subst a
  exact Prod.ext rfl (hu u ((unit_moment β t u).symm.trans hx))

theorem bias_iff (hb : 0 < β) (ht : 0 < t) (x : ℝ) :
    (∃! v, Mixing.output t (fun r => tanh (β*r)) v = x) ↔ |x| < 1 := by
  have h : 0 < 2 * β := by positivity
  have hh := (unit_equiv h t x).symm.trans (grand_iff h ht 1 x)
  rwa [show 2*β/2 = β by ring,show cap 1 = 1 by norm_num [cap]] at hh

end

end DFT.Lattice.Bridge.ThermalDimer
