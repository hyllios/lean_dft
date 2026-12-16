/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Bands.Boundary.EdgeWeight

/-!
# Large density change from an exponentially small edge field

For hopping ratio one eighth, reversing the local field of
magnitude eight to the minus N changes the first occupation by
more than three quarters, with fixed chemical potential.

## Main results

* `contrast` compares the two endpoint densities.
* `weak_field` gives a concrete sequence tending to zero.
-/

namespace QM.Finite.Bands.Boundary

noncomputable section
open Matrix Real QM.Finite
open scoped InnerProductSpace

namespace SSH

variable {N : ℕ} {r w h e : ℝ}
open Filter Topology

def occupation (N : ℕ) (r h : ℝ) :=
  (specProj (chain N r 0 h) 0 (a 0) (a 0)).re

lemma occupied (N : ℕ) (r h : ℝ) :
    occupation N r h = mass r h {i : Site N | energy r h i < 0} (a 0) := by
  rw [occupation,specProj,local_average (hermitian N r 0 h),Complex.ofReal_re]
  unfold density mass mode energy
  generalize (hermitian N r 0 h).eigenvectorUnitary = U
  generalize (hermitian N r 0 h).eigenvalues = E
  simp only [mul_ite,mul_one,mul_zero]
  exact (Finset.sum_filter (fun i => E i < 0) (fun i => ‖U.val (a 0) i‖^2)).symm

lemma empty (N : ℕ) (r h : ℝ) :
    1-occupation N r h = mass r h {i : Site N | ¬energy r h i < 0} (a 0) := by
  rw [occupied,sub_eq_iff_eq_add',← total r h (a (0 : Fin (N + 1)))]
  exact (Finset.sum_filter_add_sum_filter_not _ (fun i => energy r h i < 0) _).symm

theorem contrast (hr : 0 < r) (hr' : r < 1) (hh : r ^ N ≤ h) :
    occupation N r h ≤ (budget r)^2 ∧ 1-occupation N r (-h) ≤ (budget r)^2 := by
  have hp := lt_of_lt_of_le (by positivity : 0 < r^N) hh
  rw [occupied,empty]
  constructor
  · apply edge_weight hr hr' (hh.trans (le_abs_self h))
    intro i hi
    exact mul_nonpos_of_nonpos_of_nonneg (Finset.mem_filter.mp hi).2.le hp.le
  · apply edge_weight hr hr' (by rwa [abs_neg,abs_of_pos hp])
    intro i hi
    exact mul_nonpos_of_nonneg_of_nonpos (not_lt.mp (Finset.mem_filter.mp hi).2)
      (neg_nonpos.mpr hp.le)

theorem weak_field :
    Tendsto (fun N : ℕ => (1/8 : ℝ)^N) atTop (𝓝 0) ∧
    ∀ N : ℕ, 3/4 < occupation N (1/8) (-((1/8)^N)) - occupation N (1/8) ((1/8)^N) := by
  refine ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),fun N => ?_⟩
  obtain ⟨h₁,h₂⟩ := contrast (by norm_num : (0 : ℝ) < 1/8) (by norm_num) (le_refl ((1/8)^N))
  norm_num [budget] at h₁ h₂
  linarith

end SSH

end

end QM.Finite.Bands.Boundary
