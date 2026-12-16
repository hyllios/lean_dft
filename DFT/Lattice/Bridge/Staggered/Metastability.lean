/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Staggered.Transition
import DFT.Lattice.Bridge.Staggered.Branches
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# A metastable normal solution in the scalar approximation

Subtract a small positive quadratic before applying the second
derivative test. This gives strictness in a punctured neighborhood.

## Main results

* `local_stability` tests the origin by the linearized slope.
* `metastability` compares with a lower trial value at positive temperature.
-/

namespace DFT.Lattice.Bridge.Staggered

noncomputable section
open Matrix QM.ManyBody PairedSites Onsite
open scoped ComplexOrder
open Filter Topology

variable {β g : ℝ}

theorem local_stability (hb : 0 < β) (hg : 0 < g) (hs : g * susceptibility β < 1) :
    ∀ᶠ l in 𝓝[≠] (0 : ℝ), landscape β g 0 < landscape β g l := by
  let k := (1-g*susceptibility β)/g
  have hk : 0 < k := div_pos (sub_pos.mpr hs) hg
  let f := fun l => landscape β g l - k*l^2
  have hd (x : ℝ) : HasDerivAt f (4*x/g - 4*response β x - k*(2*x)) x := by
    convert (landscape_deriv hb g x).sub (((hasDerivAt_id' x).pow 2).const_mul k) using 1
    norm_num
  have h1 : deriv f 0 = 0 := by rw [(hd 0).deriv,response_zero]; ring
  have h2 : deriv (deriv f) 0 > 0 := by
    have he : deriv f = fun x => 4*x/g - 4*response β x - k*(2*x) :=
      funext fun x => (hd x).deriv
    have h := ((((hasDerivAt_id' (0 : ℝ)).const_mul 4).div_const g).sub
      ((response_deriv β).const_mul 4)).sub (((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_mul k)
    simp only [Pi.sub_def] at h
    rw [he,h.deriv]
    unfold k
    field_simp
    linarith
  have hm := isLocalMin_of_deriv_deriv_pos h2 h1 (hd 0).continuousAt
  have hv : ∀ᶠ x in 𝓝 (0 : ℝ), f 0 ≤ f x := hm
  filter_upwards [hv.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x hx hn
  have hne : x ≠ 0 := hn
  have hp : 0 < k*x^2 := by positivity
  unfold f at hx
  linarith

theorem metastability (hg : 4 < g) :
    ∀ᶠ β in atTop, (∀ᶠ l in 𝓝[≠] (0 : ℝ), landscape β g 0 < landscape β g l) ∧
      landscape β g (g/2) < landscape β g 0 := by
  have ht := cold_landscape g (g/2)
  rw [trial (by linarith)] at ht
  filter_upwards [eventually_gt_atTop (0 : ℝ),coexist (by linarith : 2 < g),
    ht.eventually (gt_mem_nhds (show 2-g/2 < 0 by linarith))] with β hb hs hv
  refine ⟨local_stability hb (by linarith) hs.1,?_⟩
  rw [show landscape β g 0 = 0 by simp [landscape]]
  exact hv

end

end DFT.Lattice.Bridge.Staggered
