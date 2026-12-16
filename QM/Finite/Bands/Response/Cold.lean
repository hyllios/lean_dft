/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Bands.Response.Shift

/-!
# Resolving the finite one-particle spacing at low temperature

Every finite mesh misses the two Fermi points. The resulting
small compressibility has an explicit estimate in the ratio of
volume to inverse temperature.

## Main results

* `uniform_bound` controls the uniform mode on a cold mesh.
* `cold_limit` gives zero response and a diverging inverse.
-/

namespace QM.Finite.Bands.Response

noncomputable section
open Matrix Real QM.Finite
open scoped Matrix.Norms.L2Operator

variable {β x y : ℝ}

namespace Metal

variable {n j : ℕ}
open Filter Topology

lemma reciprocal (n : ℕ) :
    (∑ j ∈ Finset.range n, 1/(2*j+1 : ℝ)^2) ≤ 2 := by
  let f (k : ℕ) := -(2/(k+1 : ℝ))
  have hh (k : ℕ) : 1/(2*k+1 : ℝ)^2 ≤ f (k+1) - f k := by
    unfold f
    push_cast
    field_simp
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  calc
    _ ≤ ∑ j ∈ Finset.range n, (f (j+1) - f j) := Finset.sum_le_sum fun k _ => hh k
    _ = f n - f 0 := Finset.sum_range_sub _ _
    _ ≤ 2 := by
      have hn : f n ≤ 0 := neg_nonpos.mpr (by positivity)
      linarith [show f 0 = -2 by norm_num [f]]

lemma diag_estimate (hb : 0 < β) (hj : j ≤ n) :
    diag n β j ≤ (4*(size n)^2/β)*(1/(2*j+1 : ℝ)^2) := by
  have hs := size_pos n
  have ht := level_lower hj
  have hh := pow_le_pow_left₀ (by positivity) ht 2
  have h := (mul_le_mul_of_nonneg_right hh (positive hb (level n j)).le).trans
    (moment hb (level_pos hj).le)
  unfold diag
  field_simp at h ⊢
  linarith

theorem uniform_bound (hb : 0 < β) (n : ℕ) :
    0 < uniform n β ∧ uniform n β ≤ 8*(size n/β) := by
  have hs := size_pos n
  constructor
  · exact div_pos (Finset.sum_pos (fun _ _ => positive hb _)
      ⟨0,Finset.mem_range.mpr (Nat.succ_pos n)⟩) hs
  rw [uniform,div_le_iff₀ hs]
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1), (4*(size n)^2/β)*(1/(2*j+1 : ℝ)^2) :=
      Finset.sum_le_sum fun j hj => diag_estimate hb (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    _ ≤ (4*(size n)^2/β)*2 := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (reciprocal _) (by positivity)
    _ = _ := by ring

theorem cold_limit {α : Type*} {l : Filter α} {N : α → ℕ} {B : α → ℝ}
    (hb : ∀ᶠ k in l, 0 < B k) (ht : Tendsto (fun k => size (N k) / B k) l (𝓝 0)) :
    Tendsto (fun k => uniform (N k) (B k)) l (𝓝 0) ∧
    Tendsto (fun k => (uniform (N k) (B k))⁻¹) l atTop := by
  have hp := hb.mono fun k hk => (uniform_bound hk (N k)).1
  have hu := ht.const_mul 8
  rw [mul_zero] at hu
  have hz : Tendsto (fun k => uniform (N k) (B k)) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (hp.mono fun k hk => hk.le) (hb.mono fun k hk => (uniform_bound hk (N k)).2)
  exact ⟨hz,tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hz,hp⟩)⟩

end Metal

end

end QM.Finite.Bands.Response
