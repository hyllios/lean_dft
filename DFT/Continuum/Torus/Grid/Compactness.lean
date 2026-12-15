/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.Torus.Grid.Projection
import DFT.Continuum.Torus.Grid.Interaction

/-! # Compactness and energy convergence on the fermionic mesh -/

open Filter Topology MeasureTheory ForMathlib UnitAddTorus Finset
open DFT.Continuum.Torus.GroundState QM.ManyBody.Torus.Ring
open scoped Real ComplexConjugate InnerProductSpace ENNReal

namespace DFT.Continuum.Torus.Grid
noncomputable section

variable {N n spin b : ℕ}

private def free (n spin : ℕ) : RingInteraction n spin where
  form := 0
  hermitian := ⟨by intro x y; simp⟩
  nonnegative := by simp
  bound := ⟨0, 0, le_rfl, zero_lt_one, le_rfl, by simp⟩

variable (W : Potential (n + 1))

theorem compactness {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (u : ℕ → UnitFermion n spin) (hb : ∀ i, OnGrid (m i) (u i))
    {a : ℝ} (he : ∀ i, gridEnergy W (m i) (u i) ≤ a) :
    ∃ v : UnitFermion n spin, ∃ f : ℕ → ℕ, StrictMono f ∧
      (∀ s, Tendsto (fun i ↦ (u (f i)).val.val s) atTop (𝓝 (v.val.val s))) ∧
      Tendsto (fun i ↦ samples (m (f i)) (u (f i))) atTop (𝓝 v.val.val) ∧
      Tendsto (fun i ↦ gridDensity (m (f i)) (u (f i))) atTop (𝓝 (density v)) ∧
      energy W v ≤ a := by
  have hh (i) : internalEnergy (free n spin) (u i) + (0 : RingDual) (stateDensity (u i)) ≤
      4 * a := by
    have h := (controlled (u i) (hb i)).trans
      (mul_le_mul_of_nonneg_left ((kinetic_le W _ _).trans (he i)) (by norm_num))
    simpa [internalEnergy, free] using h
  obtain ⟨v, f, hf, hv⟩ := exists_subseq_of_ring_energy_le _ _ _ hh
  have ht := hm.comp hf.tendsto_atTop
  exact ⟨v, f, hf, hv, samples_limit (u := u ∘ f) ht hv, density_limit (u := u ∘ f) ht hv,
    energy_lower W (u := u ∘ f) ht hv fun i ↦ he (f i)⟩

theorem state_recovery (v : UnitFermion n spin) :
    (∀ᶠ b in atTop, OnGrid b (trial v b)) ∧
    Tendsto (fun b ↦ samples b (trial v b)) atTop (𝓝 v.val.val) ∧
    Tendsto (fun b ↦ gridDensity b (trial v b)) atTop (𝓝 (density v)) ∧
    Tendsto (fun b ↦ gridEnergy W b (trial v b)) atTop (𝓝 (energy W v)) := by
  have ht := trial_limit v
  exact ⟨trial_valid v, samples_limit (u := trial v) tendsto_id ht,
    density_limit (u := trial v) tendsto_id ht,
    (gridK_limit v).add (interaction_limit W (u := trial v) tendsto_id ht)⟩


theorem converging {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (u : ℕ → UnitFermion n spin) (hb : ∀ i, OnGrid (m i) (u i))
    {a : ℝ} (he : Tendsto (fun i ↦ gridEnergy W (m i) (u i)) atTop (𝓝 a)) :
    ∃ v : UnitFermion n spin, ∃ f : ℕ → ℕ, StrictMono f ∧
      (∀ s, Tendsto (fun i ↦ (u (f i)).val.val s) atTop (𝓝 (v.val.val s))) ∧
      Tendsto (fun i ↦ samples (m (f i)) (u (f i))) atTop (𝓝 v.val.val) ∧ energy W v ≤ a := by
  obtain ⟨B, hB⟩ := he.bddAbove_range
  obtain ⟨v, f, hf, hu, hs, _⟩ := compactness W hm u hb
    (a := B) (fun i ↦ hB (Set.mem_range_self i))
  refine ⟨v, f, hf, hu, hs, ?_⟩
  have ht := hm.comp hf.tendsto_atTop
  rw [energy, ← le_sub_iff_add_le]
  exact lower (u := u ∘ f) ht hu ((he.comp hf.tendsto_atTop).sub
    (interaction_limit W (u := u ∘ f) ht hu)) fun i ↦ le_sub_iff_add_le.mpr le_rfl

end
end DFT.Continuum.Torus.Grid
