/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.UniformGas.Independent

/-! # The classical constrained search for general bounded densities -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Real
open QM.ManyBody.Localization.Interface

namespace QM.ManyBody.UniformGas

/-- Fixed-number representability by a law with bounded intensity and finite cost. -/
def Available (μ : Measure X) := ∃ G : Gas, G.density = μ

def values (μ : Measure X) := {e : ℝ | ∃ G : Gas, G.density = μ ∧ G.energy = e}

/-- Canonical indirect energy for an intensity measure. -/
def search (μ : Measure X) := sInf (values μ)

variable {μ ν : Measure X} {r : ℝ}

lemma Gas.available (G : Gas) : Available G.density := ⟨G, rfl⟩

lemma Available.nonempty (h : Available μ) : (values μ).Nonempty := by
  obtain ⟨G, rfl⟩ := h
  exact ⟨_, G, rfl, rfl⟩

lemma Available.minorant (h : Available μ) (hr : ∀ G : Gas, G.density = μ → r ≤ G.energy) :
    r ≤ search μ := by
  apply le_csInf h.nonempty
  rintro _ ⟨G, hG, rfl⟩
  exact hr G hG

lemma Gas.upper (G : Gas) : search G.density ≤ G.energy := by
  refine csInf_le ⟨-direct G.P G.P / 2, ?_⟩ ⟨G, rfl, rfl⟩
  rintro _ ⟨K, h, rfl⟩
  change intensity K.P = intensity G.P at h
  unfold Gas.energy direct
  rw [h]
  linarith [show 0 ≤ ∫ a, cost a ∂K.P from integral_nonneg cost_nonneg]

lemma Available.add (h : Available μ) (g : Available ν) : Available (μ + ν) := by
  obtain ⟨L, rfl⟩ := h
  obtain ⟨K, rfl⟩ := g
  exact ⟨L.join K, L.density_join K⟩

/-- Supports may overlap. The product trial retains the exact sum of intensities. -/
theorem subadditive (h : Available μ) (g : Available ν) :
    search (μ + ν) ≤ search μ + search ν := by
  apply sub_le_iff_le_add.mp
  apply h.minorant
  intro L hL
  rw [sub_le_iff_le_add, add_comm L.energy, ← sub_le_iff_le_add]
  apply g.minorant
  intro K hK
  rw [sub_le_iff_le_add, add_comm K.energy, ← hL, ← hK, ← Gas.density_join,
    ← Gas.energy_join]
  exact Gas.upper _

lemma search_uniform {A : Set X} (hm : MeasurableSet A) :
    search (volume.restrict A) = energy A := by
  unfold search energy
  congr 1
  ext e
  constructor
  · rintro ⟨G, hG, rfl⟩
    exact ⟨G.law hm hG, rfl⟩
  · rintro ⟨L, rfl⟩
    exact ⟨L.gas, L.uniform, rfl⟩

end QM.ManyBody.UniformGas
end
