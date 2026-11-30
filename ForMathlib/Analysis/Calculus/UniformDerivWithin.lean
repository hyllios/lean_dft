/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Uniform limits of derivatives on a real interval

A pointwise limit whose derivatives converge uniformly on a convex set has the
limiting derivative within that set, including at its endpoints.
-/

open Set Filter Topology Metric

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Pass a sequence of derivatives to the limit on a convex subset of the real line.
No regularity of the individual derivatives beyond their uniform convergence is required. -/
theorem Convex.hasDerivWithinAt_of_tendstoUniformlyOn {s : Set ℝ} (hs : Convex ℝ s)
    {f v : ℕ → ℝ → V} {g w : ℝ → V}
    (hder : ∀ m, ∀ x ∈ s, HasDerivWithinAt (f m) (v m x) s x)
    (hf : ∀ x ∈ s, Tendsto (fun m => f m x) atTop (𝓝 (g x)))
    (hv : TendstoUniformlyOn v w atTop s) {x : ℝ} (hx : x ∈ s) :
    HasDerivWithinAt g (w x) s x := by
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let r := ε/5
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨n, hn⟩ := eventually_atTop.1 ((Metric.tendstoUniformlyOn_iff.mp hv) r hr)
  have bound (y : ℝ) (hy : y ∈ s) :
      ‖(g y - f n y) - (g x - f n x)‖ ≤ (2*r)*‖y-x‖ := by
    apply le_of_tendsto (((hf y hy).sub tendsto_const_nhds).sub
      ((hf x hx).sub tendsto_const_nhds)).norm
    filter_upwards [eventually_ge_atTop n] with m hm
    apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hder m t ht).sub (hder n t ht)) _ hs hx hy
    intro t ht
    have h := dist_triangle (v m t) (w t) (v n t)
    rw [← dist_eq_norm]
    apply h.trans
    rw [dist_comm (v m t) (w t)]
    linarith [hn m hm t ht, hn n le_rfl t ht]
  have localSlope := Metric.tendsto_nhds.mp
    (hasDerivWithinAt_iff_tendsto_slope.mp (hder n x hx)) r hr
  filter_upwards [self_mem_nhdsWithin, localSlope] with y hy slopeClose
  have ne : y ≠ x := hy.2
  have pos := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have slopeBound : dist (slope g x y) (slope (f n) x y) ≤ 2*r := by
    rw [dist_eq_norm, slope_def_module, slope_def_module, ← smul_sub, norm_smul, norm_inv]
    have eqn : (g y-g x) - (f n y-f n x) = (g y-f n y)-(g x-f n x) := by abel
    rw [eqn]
    exact (mul_le_mul_of_nonneg_left (bound y hy.1) (inv_nonneg.mpr pos.le)).trans_eq
      (by field_simp)
  have ha := dist_triangle (slope g x y) (slope (f n) x y) (w x)
  have hb := dist_triangle (slope (f n) x y) (v n x) (w x)
  have hc := hn n le_rfl x hx
  rw [dist_comm (w x)] at hc
  dsimp only [r] at *
  linarith
