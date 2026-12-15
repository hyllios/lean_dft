/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.UniformGas.Filling

/-! # Admissible profiles for classical local-density trials -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Real
open QM.ManyBody.Localization.Interface

namespace QM.ManyBody.UniformGas

open scoped Topology

/-- No compact support is required. The total mass may be any natural number. -/
structure Profile (ρ : X → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ ρ x
  measurable : Measurable ρ
  integrable : Integrable ρ
  bounded : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ρ x ≤ M
  mass : ∃ m : ℕ, (∫ x, ρ x) = m
  regular : ∀ᵐ x, LowerSemicontinuousAt ρ x

/-- Intensity measure with density ρ. -/
def measure (ρ : X → ℝ) : Measure X := volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)

/-- Multiply the density by an integer before expanding space. -/
def dense (ρ : X → ℝ) (N : ℕ) := (N : ℝ≥0∞) • measure ρ

variable {ρ : X → ℝ} (h : Profile ρ)

include h in
lemma Profile.available (N : ℕ) : Available (dense ρ N) := by
  obtain ⟨M, hm, hb⟩ := h.bounded
  have ha : BoundedBy (measure ρ) M := by
    rw [BoundedBy, ← withDensity_const]
    exact withDensity_mono (ae_of_all _ fun x ↦ ENNReal.ofReal_le_ofReal (hb x))
  obtain ⟨m, he⟩ := h.mass
  have ht : measure ρ univ = m := by
    rw [measure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal h.integrable (ae_of_all _ h.nonneg), he]
    simp
  exact ((fill hm ha ht).copies N).available

include h in
lemma Profile.power : Integrable fun x ↦ ρ x ^ (4 / 3 : ℝ) := by
  obtain ⟨M, hm, hb⟩ := h.bounded
  refine (h.integrable.mul_const (M ^ (1 / 3 : ℝ))).mono'
    (h.measurable.pow_const _).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hx := h.nonneg x
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx _),
    show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num,
    Real.rpow_add_of_nonneg hx zero_le_one (by norm_num), Real.rpow_one]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx (hb x) (by norm_num)) hx

end QM.ManyBody.UniformGas
end
