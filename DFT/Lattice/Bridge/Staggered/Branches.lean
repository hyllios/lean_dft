/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Staggered.Susceptibility

/-!
# Nonlinear solutions missed by the linear instability criterion

Bracket one root across the occupation jump and another around
half the coupling. The brackets can be chosen before cooling.

## Main results

* `brackets` traps two positive roots in disjoint intervals.
* `coexist` compares them with the slope at zero.
-/

namespace DFT.Lattice.Bridge.Staggered

noncomputable section
open Matrix QM.ManyBody PairedSites Onsite
open scoped ComplexOrder
open Real QM.Green Filter Topology

private lemma empty {x : ℝ} (hx : 0 < x) :
    Tendsto (fun β => fermi β 0 x) atTop (𝓝 0) := by
  have he : Tendsto (fun β : ℝ => exp (β*x)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const hx)
  simp only [fermi,sub_zero]
  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 he)

private lemma full {x : ℝ} (hx : x < 0) :
    Tendsto (fun β => fermi β 0 x) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (empty (neg_pos.mpr hx))
  simpa only [flip_fermi,sub_sub_cancel,sub_zero] using h

lemma below {l : ℝ} (hl : 0 < l) (hu : l < 1) :
    Tendsto (fun β => response β l) atTop (𝓝 0) := by
  have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub
    (empty (show 0 < l+1 by linarith))).sub (full (sub_neg.mpr hu))).div_const 2
  simpa [response] using h

lemma above {l : ℝ} (hl : 1 < l) :
    Tendsto (fun β => response β l) atTop (𝓝 (1/2)) := by
  have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub
    (empty (show 0 < l+1 by linarith))).sub (empty (sub_pos.mpr hl))).div_const 2
  simpa [response] using h

theorem brackets {a b c d g : ℝ} (ha : 0 < a) (ha' : a < 1) (hb : 1 < b)
    (hc : b < c) (hg : c < g / 2) (hd : g / 2 < d) :
    ∀ᶠ β in atTop, ∃ l m : ℝ, a < l ∧ l < b ∧ c < m ∧ m < d ∧
      feedback β g l = l ∧ feedback β g m = m := by
  have hu := (below ha ha').const_mul g
  have hv := (above hb).const_mul g
  have hw := (above (hb.trans hc)).const_mul g
  have hx := (above (show 1 < d by linarith)).const_mul g
  filter_upwards [hu.eventually (gt_mem_nhds (show g*0 < a by linarith)),
    hv.eventually (lt_mem_nhds (show b < g*(1/2) by linarith)),
    hw.eventually (lt_mem_nhds (show c < g*(1/2) by linarith)),
    hx.eventually (gt_mem_nhds (show g*(1/2) < d by linarith))] with β h1 h2 h3 h4
  let f := fun l => feedback β g l - l
  have hf : Continuous f := (continuous_const.mul (response_continuous β)).sub continuous_id'
  obtain ⟨l,hl,he⟩ := intermediate_value_Ioo (ha'.trans hb).le hf.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (f a) (f b) from ⟨sub_neg.mpr h1,sub_pos.mpr h2⟩)
  obtain ⟨m,hm,he'⟩ := intermediate_value_Ioo' (hg.trans hd).le hf.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (f d) (f c) from ⟨sub_neg.mpr h4,sub_pos.mpr h3⟩)
  exact ⟨l,m,hl.1,hl.2,hm.1,hm.2,sub_eq_zero.mp he,sub_eq_zero.mp he'⟩

theorem coexist {g : ℝ} (hg : 2 < g) :
    ∀ᶠ β in atTop, g * susceptibility β < 1 ∧
      ∃ l m : ℝ, 0 < l ∧ l < m ∧ feedback β g l = l ∧ feedback β g m = m := by
  have h := brackets (a := 1/2) (b := (4+g)/6) (c := (1+g)/3) (g := g) (d := g)
    (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith)
  filter_upwards [h,(cold_slope.const_mul g).eventually
    (gt_mem_nhds (show g*0 < 1 by linarith))] with β hβ hs
  obtain ⟨l,m,ha,hb,hc,_,hl,hm⟩ := hβ
  exact ⟨hs,l,m,by linarith,by linarith,hl,hm⟩

end

end DFT.Lattice.Bridge.Staggered
