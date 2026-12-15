/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.UniformGas.Profile

/-! # Flat profiles and almost everywhere interior points -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Real
open QM.ManyBody.Localization.Interface

namespace QM.ManyBody.UniformGas

open scoped Topology

variable {A B : Set X} {c : ℝ} {m : ℕ}

/-- Constant density on a single region. -/
def flat (c : ℝ) (A : Set X) := A.indicator (fun _ ↦ c)

/-- Almost every point of the region lies in its interior. -/
def FullInterior (A : Set X) := ∀ᵐ x, x ∈ A → A ∈ 𝓝 x

lemma interior_full (h : volume (frontier A) = 0) : FullInterior A := by
  have he : ∀ᵐ x, x ∉ frontier A := by simpa [ae_iff] using h
  filter_upwards [he] with x hx ha
  exact mem_interior_iff_mem_nhds.mp (by
    by_contra hn
    exact hx ⟨subset_closure ha, hn⟩)

lemma FullInterior.diff (h : FullInterior B) (ha : volume (frontier A) = 0) :
    FullInterior (B \ A) := by
  have he : FullInterior Aᶜ := interior_full (by rwa [frontier_compl])
  filter_upwards [h, he] with x hx hy hb
  exact inter_mem (hx hb.1) (hy hb.2)

lemma flat_profile (ha : MeasurableSet A) (hf : volume A ≠ ∞)
    (hi : FullInterior A) (hc : 0 ≤ c) (hm : volume.real A * c = m) : Profile (flat c A) := by
  have hn : ∀ x, 0 ≤ flat c A x := indicator_nonneg fun _ _ ↦ hc
  refine ⟨hn, measurable_const.indicator ha,
    (integrable_indicator_iff ha).mpr (integrableOn_const hf), ⟨c, hc, ?_⟩, ⟨m, ?_⟩, ?_⟩
  · intro x
    by_cases h : x ∈ A <;> simp [flat, h, hc]
  · rwa [flat, integral_indicator_const c ha, smul_eq_mul]
  · filter_upwards [hi] with x hx
    apply lowerSemicontinuousAt_iff.mpr
    intro b hb
    by_cases he : x ∈ A
    · filter_upwards [hx he] with y hy
      rwa [flat, indicator_of_mem hy, ← indicator_of_mem he (fun _ ↦ c)]
    · rw [flat, indicator_of_notMem he] at hb
      exact Eventually.of_forall fun y ↦ hb.trans_le (hn y)

lemma flat_integral (ha : MeasurableSet A) (c : ℝ) :
    (∫ x, flat c A x ^ (4 / 3 : ℝ)) = volume.real A * c ^ (4 / 3 : ℝ) := by
  have he : (fun x ↦ flat c A x ^ (4 / 3 : ℝ)) =
      A.indicator (fun _ ↦ c ^ (4 / 3 : ℝ)) := by
    funext x
    by_cases h : x ∈ A <;> simp [flat, h, Real.zero_rpow (by norm_num : (4 / 3 : ℝ) ≠ 0)]
  rw [he, integral_indicator_const _ ha, smul_eq_mul]

lemma flat_measure (ha : MeasurableSet A) (c : ℝ) :
    measure (flat c A) = ENNReal.ofReal c • volume.restrict A := by
  have he : (fun x ↦ ENNReal.ofReal (flat c A x)) =
      A.indicator (fun _ ↦ ENNReal.ofReal c) := by
    funext x
    by_cases h : x ∈ A <;> simp [flat, h]
  rw [measure, he, withDensity_indicator ha, withDensity_const]

end QM.ManyBody.UniformGas
end
