/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Bands.Response.Scaling

/-!
# The level-spacing crossover in the uniform response

The scale is the ratio of inverse temperature to the
number of momenta on one quarter of the band.

## Main results

* `crossover` gives the convergent series for every positive finite ratio.
* `endpoints` connects it to the two distinct limiting values.
-/

namespace QM.Finite.Bands.Response

noncomputable section
open Matrix Real QM.Finite
open scoped Matrix.Norms.L2Operator

variable {β x y : ℝ}

namespace Metal

variable {n j : ℕ}
open Filter Topology

variable {c : ℝ}

theorem crossover {α : Type*} {l : Filter α} {N : α → ℕ} {B : α → ℝ}
    (hn : Tendsto N l atTop) (hc : 0 < c)
    (ht : Tendsto (fun k => B k / size (N k)) l (𝓝 c)) :
    Tendsto (fun k => uniform (N k) (B k)) l (𝓝 (profile c)) := by
  have hd : ∀ᶠ k in l, ∀ j, ‖term (N k) (B k) j‖ ≤ cap (c/2) j := by
    filter_upwards [ht.eventually (lt_mem_nhds (half_lt_self hc))] with k hk
    exact term_bound (half_pos hc) hk.le
  exact (tendsto_tsum_of_dominated_convergence (cap_sum _) (term_limit hn ht) hd).congr
    fun _ => as_sum _ _

lemma ratio (c : ℝ) (n : ℕ) : c*size n / size n = c := mul_div_cancel_right₀ _ (size_pos n).ne'

lemma fixed_ratio (c : ℝ) :
    Tendsto (fun n => c*size n / size n) atTop (𝓝 c) :=
  tendsto_const_nhds.congr fun n => (ratio c n).symm

theorem profile_sum (hc : 0 < c) : Summable (fun j => c*slope 1 (c*linear j)) := by
  refine (cap_sum c).of_norm_bounded fun j => ?_
  have h := term_limit (tendsto_id : Tendsto (fun n : ℕ => n) atTop atTop) (fixed_ratio c) j
  exact le_of_tendsto h.norm (Eventually.of_forall fun n => term_bound hc (ratio c n).symm.le j)

theorem profile_bounds (hc : 0 < c) :
    0 ≤ profile c ∧ profile c ≤ 8/c ∧ |profile c - 1/(2*π)| ≤ c := by
  have h := crossover (tendsto_id : Tendsto (fun n : ℕ => n) atTop atTop) hc (fixed_ratio c)
  have hp (n : ℕ) := mul_pos hc (size_pos n)
  refine ⟨ge_of_tendsto h (Eventually.of_forall fun n => (uniform_bound (hp n) n).1.le),
    le_of_tendsto h (Eventually.of_forall fun n => ?_),?_⟩
  · have := size_pos n
    exact (uniform_bound (hp n) n).2.trans_eq (by field_simp)
  · have hw := wave_limit (tendsto_id : Tendsto (fun n : ℕ => n) atTop atTop)
      (size_limit.const_mul_atTop hc)
    refine le_of_tendsto (h.sub hw).abs (Eventually.of_forall fun n => ?_)
    exact (uniform_wave (hp n) n).trans_eq (ratio c n)

theorem endpoints :
    Tendsto profile (𝓝[>] 0) (𝓝 (1/(2*π))) ∧ Tendsto profile atTop (𝓝 0) := by
  constructor
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ)))
      (Eventually.of_forall fun c => norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with c hc
    rw [Real.norm_eq_abs]
    exact (profile_bounds hc).2.2
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := (8 : ℝ))).div_atTop
        (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with c hc
      exact (profile_bounds hc).1
    · filter_upwards [eventually_gt_atTop 0] with c hc
      exact (profile_bounds hc).2.1

end Metal

end

end QM.Finite.Bands.Response
