/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Bands.Response.Cold
import QM.Finite.Bands.Response.Warm
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Resolving the modes nearest the Fermi points

The scaled energy and Fermi slope converge at each fixed
offset from a crossing. A summable majorant independent of
mesh size holds above any positive scaled temperature ratio.

## Main results

* `linear_limit` gives the scaled energy of a fixed level.
* `term_bound` gives a summable envelope.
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

def linear (j : ℕ) := (2*j+1 : ℝ)*π/2
def term (n : ℕ) (β : ℝ) (j : ℕ) := if j ≤ n then diag n β j / size n else 0
def profile (c : ℝ) := ∑' j, c*slope 1 (c*linear j)
def cap (c : ℝ) (j : ℕ) := (4/c)*(1/(2*j+1 : ℝ)^2)

theorem linear_limit (j : ℕ) :
    Tendsto (fun n => size n * level n j) atTop (𝓝 (linear j)) := by
  have ht : Tendsto step atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (size_limit.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
  have ha : Tendsto (fun n => angle n j) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => (angle_pos n j).ne'⟩
    simpa only [mul_zero,angle] using ht.const_mul (2*j+1 : ℝ)
  have he := (tendsto_sin_div_nhdsNE_zero.comp ha).const_mul (linear j)
  rw [mul_one] at he
  refine he.congr fun n => ?_
  change linear j * (sin (angle n j)/angle n j) = _
  rw [level]
  have := angle_pos n j
  field_simp
  unfold linear angle
  linear_combination -(2*j+1 : ℝ)*sin ((2*j+1 : ℝ)*step n)/2 * step_mul n

lemma as_sum (n : ℕ) (β : ℝ) : ∑' j, term n β j = uniform n β := by
  rw [tsum_eq_sum (s := Finset.range (n+1)) (fun k hk => by
    simp [term,show ¬k ≤ n by simp at hk; omega]),uniform,Finset.sum_div]
  exact Finset.sum_congr rfl fun j hj => ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

lemma cap_sum (c : ℝ) : Summable (cap c) := by
  have he : Summable (fun j : ℕ => 1/(2*j+1 : ℝ)^2) :=
    summable_of_sum_range_le (fun j => by positivity) (reciprocal)
  exact he.mul_left _

theorem term_bound (hc : 0 < c) (hb : c ≤ β / size n) (j : ℕ) :
    ‖term n β j‖ ≤ cap c j := by
  have hs := size_pos n
  have hp := (le_div_iff₀ hs).mp hb
  have hb' := lt_of_lt_of_le (mul_pos hc hs) hp
  rw [term,cap]
  split
  · rename_i hj
    rw [Real.norm_eq_abs,abs_of_pos (div_pos (show 0 < diag n β j from positive hb' _) hs)]
    refine (div_le_div_of_nonneg_right (diag_estimate hb' hj) hs.le).trans ?_
    field_simp
    linarith
  · rw [norm_zero]
    positivity

theorem term_limit {α : Type*} {l : Filter α} {N : α → ℕ} {B : α → ℝ}
    (hn : Tendsto N l atTop) (ht : Tendsto (fun k => B k / size (N k)) l (𝓝 c)) (j : ℕ) :
    Tendsto (fun k => term (N k) (B k) j) l (𝓝 (c*slope 1 (c*linear j))) := by
  have hs : Continuous (slope 1) := by unfold slope; fun_prop (disch := intro; positivity)
  have hh := ht.mul (hs.continuousAt.tendsto.comp (ht.mul ((linear_limit j).comp hn)))
  refine hh.congr' ?_
  filter_upwards [hn.eventually (eventually_ge_atTop j)] with k hk
  simp only [Function.comp_apply,term,ite_eq_left hk,diag,slope,one_mul]
  have := size_pos (N k)
  rw [show B k / size (N k)*(size (N k)*level (N k) j) = B k*level (N k) j by field_simp]
  ring

end Metal

end

end QM.Finite.Bands.Response
