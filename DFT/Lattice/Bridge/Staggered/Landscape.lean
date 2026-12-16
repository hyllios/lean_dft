/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Staggered.Stationary
import DFT.Lattice.Bridge.Staggered.Ramp

/-!
# Exact relative free energy and its zero-temperature limit

The difference of two thermal free energies is fixed by the
occupation derivative and its value at zero. The limiting
functional has corners at plus and minus unit field.

## Main results

* `relative` gives the finite-temperature formula.
* `cold_landscape` derives the limiting energy on the whole real axis.
-/

namespace DFT.Lattice.Bridge.Staggered

noncomputable section
open Matrix QM.ManyBody PairedSites Onsite
open scoped ComplexOrder
open Real QM.Green Filter Topology

def cold (g l : ℝ) := 2*l^2/g - 2*max 0 (|l|-1)

private def levels (β g l : ℝ) := 2*l^2/g + 2*l -
  2*(ramp β (l+1) + ramp β (l-1) - ramp β 1 - ramp β (-1))

private lemma levels_deriv {β : ℝ} (hb : 0 < β) (g l : ℝ) :
    HasDerivAt (levels β g) (4*l/g - 4*response β l) l := by
  have hp := (ramp_deriv hb (l+1)).comp (h := fun x => x+1) l ((hasDerivAt_id' l).add_const 1)
  have hm := (ramp_deriv hb (l-1)).comp (h := fun x => x-1) l ((hasDerivAt_id' l).sub_const 1)
  have hs := ((((hp.add hm).sub_const (ramp β 1)).sub_const (ramp β (-1))).const_mul 2)
  have ht := ((((hasDerivAt_id' l).pow 2).const_mul 2).div_const g).add
    ((hasDerivAt_id' l).const_mul 2)
  convert ht.sub hs using 1
  · rfl
  unfold response
  push_cast
  ring

theorem relative {β : ℝ} (hb : 0 < β) (g l : ℝ) : landscape β g l =
    2*l^2/g + 2*l - 2*(ramp β (l+1) + ramp β (l-1) - ramp β 1 - ramp β (-1)) := by
  let f := fun x => landscape β g x - levels β g x
  have hd (x : ℝ) : HasDerivAt f 0 x := by
    have h := (landscape_deriv hb g x).sub (levels_deriv hb g x)
    rwa [sub_self] at h
  have h := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) l 0
  have hz : f 0 = 0 := by simp [f,landscape,levels]
  exact sub_eq_zero.mp (h.trans hz)

private lemma corner (g l : ℝ) :
    2*l^2/g + 2*l - 2*(max (l+1) 0 + max (l-1) 0 - max 1 0 - max (-1) 0) = cold g l := by
  unfold cold
  rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 1),max_eq_right (by norm_num : (-1 : ℝ) ≤ 0)]
  rcases le_total l 0 with h | h
  · rw [abs_of_nonpos h,max_eq_right (by linarith : l-1 ≤ 0)]
    rcases le_total l (-1) with k | k
    · rw [max_eq_right (by linarith : l+1 ≤ 0),max_eq_right (by linarith : 0 ≤ -l-1)]; ring
    rw [max_eq_left (by linarith : 0 ≤ l+1),max_eq_left (by linarith : -l-1 ≤ 0)]; ring
  rw [abs_of_nonneg h,max_eq_left (by linarith : 0 ≤ l+1),max_comm (l-1)]
  ring

theorem cold_landscape (g l : ℝ) :
    Tendsto (fun β => landscape β g l) atTop (𝓝 (cold g l)) := by
  have h := (((ramp_limit (l+1)).add (ramp_limit (l-1))).sub
    (ramp_limit 1)).sub (ramp_limit (-1))
  have he := (h.const_mul 2).const_sub (2*l^2/g + 2*l)
  rw [corner] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hb
  exact (relative hb g l).symm

end

end DFT.Lattice.Bridge.Staggered
