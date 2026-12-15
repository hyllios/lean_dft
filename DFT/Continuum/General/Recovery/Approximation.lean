/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.General.Recovery.Cost

/-! # Cost control and separated finite-matrix approximation -/

open MeasureTheory QM.ManyBody.CoordinateScaling
open Set Filter Finset
open scoped Topology

namespace DFT.Continuum.General.Scaling.Recovery
noncomputable section

variable {d : ℕ} {ρ φ : Site d → ℝ}

variable {r : ℝ} {p : Plan ρ}

namespace Tiles
variable (T : Tiles φ r)

variable (a : Axis d) {h : ℝ}

private theorem sum_bound (z : Config d 2) {k : ℝ} (hk : 0 ≤ k)
    (hc : ∀ i j, T.weight i j z ≠ 0 → T.C a h i j ≤ k) :
    ∑ i, ∑ j, T.C a h i j * T.weight i j z ≤ k := by
  calc
    _ ≤ ∑ i, ∑ j, k * T.weight i j z := by
      refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
      by_cases hw : T.weight i j z = 0
      · simp [hw]
      exact mul_le_mul_of_nonneg_right (hc i j hw) (mul_nonneg (T.qn _ _) (T.qn _ _))
    _ = k * ((∑ i, T.q i (z 0)) * ∑ j, T.q j (z 1)) := by
      simp only [weight, ← mul_sum, ← sum_mul]
    _ ≤ k := mul_le_of_le_one_right hk
      ((mul_le_of_le_one_left (sum_nonneg fun j _ ↦ T.qn j _) (T.le _)).trans (T.le _))

/-- The extra cost is controlled by the localization radius and by the
probability of a narrow slab for the projected separation. -/
theorem estimate (hh : 0 < h) (hr : 0 < r) {δ : ℝ} (hd : 6 * r ≤ δ) :
    bill (T.C a h) (T.initial p) ≤ p.energy + 4 * r / h ^ 2 +
      p.law.real {z | |a.f (z 0) - a.f (z 1)| ≤ δ} * h⁻¹ := by
  let _ := p.prob
  let S := {z : Config d 2 | |a.f (z 0) - a.f (z 1)| ≤ δ}
  have hs : MeasurableSet S := measurableSet_le
    (continuous_abs.comp ((a.f.continuous.comp (continuous_apply 0)).sub
      (a.f.continuous.comp (continuous_apply 1)))).measurable measurable_const
  let D (i j : T.I) (z : Config d 2) := T.C a h i j * T.weight i j z
  have hi (i j) : Integrable (D i j) p.law := (T.wi p i j).const_mul _
  have he : bill (T.C a h) (T.initial p) = ∫ z, ∑ i, ∑ j, D i j z ∂p.law := by
    rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi i j)]
    unfold bill
    refine sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ (fun j _ ↦ hi i j)]
    simp only [D, integral_const_mul, initial]
  let g := S.indicator (fun _ ↦ h⁻¹)
  have hg : Integrable g p.law := (integrable_const _).indicator hs
  have hb : Integrable (fun z ↦ repulsion z + 4 * r / h ^ 2) p.law :=
    p.finite.add (integrable_const _)
  have he' : (∫ z, repulsion z + 4 * r / h ^ 2 + g z ∂p.law) =
      p.energy + 4 * r / h ^ 2 + p.law.real S * h⁻¹ := by
    unfold g at hg ⊢
    rw [integral_add hb hg,
      integral_add p.finite (integrable_const _), integral_const, integral_indicator_const _ hs,
      probReal_univ, one_smul, smul_eq_mul]
    rfl
  rw [he, ← he']
  refine integral_mono (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi i j)
    ((p.finite.add (integrable_const _)).add hg) fun z ↦ ?_
  have hn : 0 ≤ repulsion z := inv_nonneg.mpr (norm_nonneg _)
  have hn' : 0 ≤ repulsion z + 4 * r / h ^ 2 := by positivity
  unfold g
  by_cases hz : z ∈ S
  · rw [Set.indicator_of_mem hz]
    exact (T.sum_bound a z (inv_pos.mpr hh).le (fun _ _ _ ↦
      (a.capped hh r _ _).2)).trans (le_add_of_nonneg_left hn')
  rw [Set.indicator_of_notMem hz, add_zero]
  apply T.sum_bound a z hn'
  intro i j hw
  obtain ⟨hi', hj'⟩ := mul_ne_zero_iff.mp hw
  exact a.good hh hr (T.close i _ hi') (T.close j _ hj') (hd.trans_lt (lt_of_not_ge hz))

end Tiles

/-- Smoothable discrete data with exact marginals and a common gap
between the projections of occupied pairs of windows. -/
structure Localized (φ : Site d → ℝ) where
  r : ℝ
  pos : 0 < r
  a : Axis d
  t : Tiles φ r
  B : t.I → t.I → ℝ
  C : t.I → t.I → ℝ
  coupled : Coupled t.m B
  symm : ∀ i j, B i j = B j i
  safe : ∀ i j x y, B i j ≠ 0 → t.b i x ≠ 0 → t.b j y ≠ 0 →
    2 * r < |a.f x - a.f y| ∧ (radius (x - y))⁻¹ ≤ C i j

theorem approximate (p : Plan ρ) (hc : Continuous φ) (hk : HasCompactSupport φ)
    (hρ : ∀ x, ρ x = 2 * φ x ^ 2) {ε : ℝ} (he : 0 < ε) :
    ∃ L : Localized φ, bill L.C L.B < p.energy + ε := by
  let _ := p.prob
  have hm := marginal_apply hc hk hρ
  let _ := prob p hm
  obtain ⟨a, hsep⟩ := axis p
  obtain ⟨s, hs, hsl⟩ := a.slabs φ
  let h := s / 6
  have hh : 0 < h := by unfold h; positivity
  obtain ⟨δ, hd, hexc⟩ := thin (a.f.continuous.measurable.comp (measurable_pi_apply 0))
    (a.f.continuous.measurable.comp (measurable_pi_apply 1)) hsep
    (by positivity : 0 < ε / 2 * h)
  let r := min (h / 2) (min (δ / 6) (ε * h ^ 2 / 16))
  have hr : 0 < r := by unfold r; positivity
  have hrh : r < h := (min_le_left _ _).trans_lt (half_lt_self hh)
  have hdr : 6 * r ≤ δ := by
    have hu : r ≤ δ / 6 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have her : 4 * r / h ^ 2 < ε / 2 := by
    have hu : r ≤ ε * h ^ 2 / 16 := (min_le_right _ _).trans (min_le_right _ _)
    rw [div_lt_iff₀ (by positivity)]
    linarith [mul_pos he (pow_pos hh 2)]
  obtain ⟨T⟩ := tiles hk hr
  have cheap := T.cheap a hh hrh (by rw [show 12 * h = 2 * s by unfold h; ring]; exact hsl)
  obtain ⟨B, hb, ho, hp, hsym⟩ := (T.coupled p hc hm).symmetric (T.total hc) cheap
    (inv_pos.mpr hh) (fun _ _ ↦ (a.capped hh r _ _).1) (fun _ _ ↦ a.symm _ _ _ _)
  refine ⟨⟨r, hr, a, T, B, T.C a h, hb, hsym, ?_⟩, ?_⟩
  · intro i j x y hij hx hy
    exact a.safe hh (T.near i x (mul_ne_zero_iff.mp hx).2)
      (T.near j y (mul_ne_zero_iff.mp hy).2) (hp i j hij)
  apply (ho.trans (T.estimate (p := p) a hh hr hdr)).trans_lt
  have ht : p.law.real {z | |a.f (z 0) - a.f (z 1)| ≤ δ} * h⁻¹ < ε / 2 := by
    rw [← div_eq_mul_inv, div_lt_iff₀ hh]
    exact hexc
  linarith

end
end DFT.Continuum.General.Scaling.Recovery
