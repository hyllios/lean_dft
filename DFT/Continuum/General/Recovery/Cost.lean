/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.General.Recovery.Finite

/-! # Capped Coulomb costs for localization windows -/

open MeasureTheory QM.ManyBody.CoordinateScaling
open Set Filter Finset
open scoped Topology

namespace DFT.Continuum.General.Scaling.Recovery
noncomputable section

variable {d : ℕ} {ρ φ : Site d → ℝ}

variable {r : ℝ}

lemma rad_flip (x y : Site d) : radius (x - y) = radius (y - x) := by
  simp only [radius, WithLp.toLp_sub, norm_sub_rev]

private lemma tri (x y z : Site d) : radius (x - z) ≤ radius (x - y) + radius (y - z) := by
  rw [← sub_add_sub_cancel x y z]
  unfold radius
  rw [WithLp.toLp_add]
  exact norm_add_le _ _

private lemma shift {x y u v : Site d} (hx : radius (x - u) < r)
    (hy : radius (y - v) < r) : radius (x - y) < radius (u - v) + 2 * r := by
  rw [rad_flip] at hy
  linarith [tri x u y, tri u v y]

namespace Axis
variable (a : Axis d) {h : ℝ} {x y u v : Site d}

private lemma shift_f (a : Axis d) (hx : radius (x - u) < r) (hy : radius (y - v) < r) :
    |a.f x - a.f y| < |a.f u - a.f v| + 2 * r := by
  have hh := abs_sub_le (a.f u) (a.f v) (a.f y)
  rw [abs_sub_comm (a.f v)] at hh
  linarith [a.bound x u, a.bound y v, abs_sub_le (a.f x) (a.f u) (a.f y)]

/-- Penalize changes of order along the projection and cap the singularity. -/
def cost (h r : ℝ) (u v : Site d) :=
  if |a.f u - a.f v| ≤ 4 * r then h⁻¹ else (max h (radius (u - v) - 2 * r))⁻¹

lemma symm (h r : ℝ) (u v : Site d) : a.cost h r u v = a.cost h r v u := by
  rw [cost, cost, rad_flip, abs_sub_comm]

lemma capped (hh : 0 < h) (r : ℝ) (u v : Site d) :
    0 ≤ a.cost h r u v ∧ a.cost h r u v ≤ h⁻¹ := by
  unfold cost
  split
  · exact ⟨by positivity, le_rfl⟩
  exact ⟨inv_nonneg.mpr (hh.le.trans (le_max_left _ _)), inv_anti₀ hh (le_max_left _ _)⟩

lemma far (hh : 0 < h) (hr : r < h) (hu : 6 * h ≤ |a.f u - a.f v|) :
    a.cost h r u v ≤ h⁻¹ / 3 := by
  rw [cost, ite_eq_right (by linarith), show h⁻¹ / 3 = (3 * h)⁻¹ by field_simp]
  exact inv_anti₀ (by positivity) (le_max_of_le_right (by linarith [a.bound u v]))

lemma safe (hh : 0 < h) (hx : radius (x - u) < r) (hy : radius (y - v) < r)
    (hc : a.cost h r u v < h⁻¹) :
    2 * r < |a.f x - a.f y| ∧ (radius (x - y))⁻¹ ≤ a.cost h r u v := by
  rw [cost] at hc ⊢
  split_ifs at hc ⊢ with hs
  · exact False.elim (lt_irrefl _ hc)
  have he := (inv_lt_inv₀ (lt_max_of_lt_left hh) hh).mp hc
  have ht : h < radius (u - v) - 2 * r := by simpa using he
  rw [max_eq_right ht.le]
  rw [rad_flip] at hx hy
  constructor
  · linarith [a.shift_f hx hy]
  exact inv_anti₀ (hh.trans ht) (by linarith [shift hx hy])

private lemma reciprocal {x y h r : ℝ} (hh : 0 < h) (hr : 0 < r)
    (hy : h ≤ y) (hx : 0 < x) (he : x ≤ y + 4 * r) :
    y⁻¹ ≤ x⁻¹ + 4 * r / h ^ 2 := by
  have hp := hh.trans_le hy
  by_cases ho : x ≤ y
  · exact (inv_anti₀ hx ho).trans (le_add_of_nonneg_right (by positivity))
  have hs : h ^ 2 ≤ x * y := by
    rw [sq]
    exact mul_le_mul (hy.trans (le_of_not_ge ho)) hy hh.le hx.le
  rw [add_comm, ← sub_le_iff_le_add, ← one_div, ← one_div x,
    div_sub_div _ _ hp.ne' hx.ne']
  rw [one_mul, mul_one, mul_comm y]
  exact (div_le_div_of_nonneg_right (show x - y ≤ 4 * r by linarith)
    (mul_pos hx hp).le).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hs)

lemma good (hh : 0 < h) (hr : 0 < r) (hx : radius (x - u) < r)
    (hy : radius (y - v) < r) (hf : 6 * r < |a.f x - a.f y|) :
    a.cost h r u v ≤ (radius (x - y))⁻¹ + 4 * r / h ^ 2 := by
  rw [cost, ite_eq_right (by linarith [a.shift_f hx hy])]
  exact reciprocal hh hr (le_max_left _ _) (by linarith [a.bound x y])
    (by linarith [shift hx hy, le_max_right h (radius (u - v) - 2 * r)])

end Axis

namespace Tiles
variable (T : Tiles φ r) (a : Axis d) {h : ℝ}

/-- The finite cost at the chosen mesh. -/
def C (a : Axis d) (h : ℝ) (i j : T.I) := a.cost h r (T.center i) (T.center j)

lemma close (i : T.I) (x) (hx : T.q i x ≠ 0) : radius (x - T.center i) < r :=
  T.near i x fun he ↦ hx (by simp [q, he])

lemma cheap [IsFiniteMeasure (marginal φ)] (hh : 0 < h) (hr : r < h)
    (hs : ∀ y, (marginal φ).real {x | |a.f x - a.f y| ≤ 12 * h} < 1 / 2) :
    Cheap T.m (T.C a h) h⁻¹ := by
  classical
  have row (i : T.I) : ∑ j, (if h⁻¹ / 3 < T.C a h i j then T.m j else 0) < 1 / 2 := by
    let S := {x | |a.f x - a.f (T.center i)| ≤ 12 * h}
    have hS : MeasurableSet S := measurableSet_le
      (continuous_abs.comp (a.f.continuous.sub continuous_const)).measurable measurable_const
    let g (j : T.I) := if h⁻¹ / 3 < T.C a h i j then T.q j else fun _ ↦ (0 : ℝ)
    have hi (j) : Integrable (g j) (marginal φ) := by
      unfold g
      split
      · exact T.qi j
      exact integrable_zero _ _ _
    have he (j) : (if h⁻¹ / 3 < T.C a h i j then T.m j else 0) =
        ∫ x, g j x ∂marginal φ := by
      unfold g
      split <;> simp [m]
    simp_rw [he]
    rw [← integral_finsetSum _ (fun j _ ↦ hi j)]
    apply lt_of_le_of_lt _ (hs (T.center i))
    change _ ≤ (marginal φ).real S
    rw [← integral_indicator_one hS]
    refine integral_mono (integrable_finsetSum _ (fun j _ ↦ hi j))
      ((integrable_const _).indicator hS) fun x ↦ ?_
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      refine le_trans (b := ∑ j, T.q j x) (sum_le_sum fun j _ ↦ ?_) (T.le x)
      unfold g
      split
      · exact le_rfl
      exact T.qn j x
    rw [Set.indicator_of_notMem hx]
    apply le_of_eq
    refine sum_eq_zero fun j _ ↦ ?_
    unfold g
    split
    · rename_i hbad
      by_contra hn
      have hy : |a.f (T.center i) - a.f (T.center j)| < 6 * h :=
        lt_of_not_ge fun hf ↦ hbad.not_ge (a.far hh hr hf)
      rw [abs_sub_comm] at hy
      exact hx (show |a.f x - a.f (T.center i)| ≤ 12 * h by
        linarith [abs_sub_le (a.f x) (a.f (T.center j)) (a.f (T.center i)),
          (a.bound x _).trans_lt (T.close j x hn)])
    rfl
  refine ⟨row, fun j ↦ ?_⟩
  have he (i) : T.C a h i j = T.C a h j i := a.symm _ _ _ _
  simp_rw [he]
  exact row j

end Tiles

end
end DFT.Continuum.General.Scaling.Recovery
