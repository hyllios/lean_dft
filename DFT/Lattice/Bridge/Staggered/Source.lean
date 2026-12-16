/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Staggered.Thermal

/-!
# Inverting the staggered Gibbs response

Writing x for the exponential of the scaled level near zero
reduces the two Fermi factors to a quadratic equation with a
unique positive root.

## Main results

* `source_fit` gives the exact fit at every positive temperature.
* `cooling` computes the first thermal correction to the field.
-/

namespace DFT.Lattice.Bridge.Staggered

noncomputable section
open Matrix QM.ManyBody PairedSites Onsite
open scoped ComplexOrder
open Real QM.Green QM.Finite Filter Topology

def root (r k : ℝ) :=
  (r*(1+k) + √(r^2*(1+k)^2 + (1-4*r^2)*k)) / (1-2*r)

def strength (r β : ℝ) := 1 + log (root r (exp (-2*β))) / β

variable {r β : ℝ} (hr : 0 < r) (hs : r < 1 / 2)

include hr hs in
lemma root_pos {k : ℝ} (hk : 0 < k) : 0 < root r k := by
  have hd : 0 < 1-2*r := by linarith
  unfold root
  positivity

include hr hs in
lemma root_eq {k : ℝ} (hk : 0 < k) :
    (1-2*r)*root r k ^ 2 - 2*r*(1+k)*root r k - (1+2*r)*k = 0 := by
  have hd : 0 < 1-2*r := by linarith
  have h : 0 < 1-4*r^2 := by nlinarith
  have he := sq_sqrt (show 0 ≤ r^2*(1+k)^2 + (1-4*r^2)*k by positivity)
  unfold root
  generalize √(r^2*(1+k)^2 + (1-4*r^2)*k) = s at he ⊢
  field_simp
  linear_combination he

include hr hs in
theorem invert (hb : 0 < β) : response β (strength r β) = r := by
  let k := exp (-2*β)
  have hk : 0 < k := exp_pos _
  let x := root r k
  have hx : 0 < x := root_pos hr hs hk
  have hm : exp (β*(strength r β-1)) = x := by
    rw [strength,add_sub_cancel_left,mul_div_cancel₀ _ hb.ne',exp_log hx]
  have hp : exp (β*(strength r β+1)) = x/k := by
    rw [show β*(strength r β+1) = β*(strength r β-1) - (-2*β) by ring,exp_sub,hm]
  rw [response,fermi,fermi,sub_zero,sub_zero,hm,hp]
  have he : (1-2*r)*x^2 - 2*r*(1+k)*x - (1+2*r)*k = 0 := root_eq hr hs hk
  field_simp
  linear_combination he

include hr hs in
theorem source_fit (hb : 0 < β) : Fit (gibbs (line (strength r β)) β) r := by
  have h := thermal_data hb (strength r β)
  rw [invert hr hs hb] at h
  exact h

include hr hs in
theorem cooling :
    Tendsto (strength r) atTop (𝓝 1) ∧
    Tendsto (fun β => β*(strength r β-1)) atTop (𝓝 (log (2*r/(1-2*r)))) := by
  have hd : 0 < 1-2*r := by linarith
  have hk : Tendsto (fun β : ℝ => exp (-2*β)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))
  have hc : Continuous (root r) := by unfold root; fun_prop
  have hv : root r 0 = 2*r/(1-2*r) := by
    simp [root,sqrt_sq hr.le,two_mul]
  have hx : Tendsto (fun β => root r (exp (-2*β))) atTop (𝓝 (2*r/(1-2*r))) := by
    rw [← hv]
    exact (hc.tendsto 0).comp hk
  have hl := hx.log (by positivity)
  constructor
  · unfold strength
    simpa only [add_zero,id_eq] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (hl.div_atTop tendsto_id)
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hb
  rw [strength,add_sub_cancel_left,mul_div_cancel₀ _ hb.ne']

end

end DFT.Lattice.Bridge.Staggered
