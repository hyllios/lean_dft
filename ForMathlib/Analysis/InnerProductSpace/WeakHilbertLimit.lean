/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# Weak subsequences in a Hilbert ball

## Main results

* `exists_subseq_inner_tendsto_of_norm_le` transports sequential Banach–Alaoglu through
  the Riesz isometry. The weak limit retains the radius of the original closed ball.
  (statement approved by Miguel 2026-12-01)
-/

namespace InnerProductSpace

open Set Filter Topology

/-- A bounded sequence in a separable real or complex Hilbert space has a weakly convergent
subsequence whose limit belongs to the same closed ball. -/
theorem exists_subseq_inner_tendsto_of_norm_le_over (𝕜 : Type*) [RCLike 𝕜]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (u : ℕ → H) {R : ℝ} (hu : ∀ n, ‖u n‖ ≤ R) :
    ∃ (φ : ℕ → ℕ) (v : H), StrictMono φ ∧
      (∀ z : H, Tendsto (fun n => inner 𝕜 (u (φ n)) z) atTop (𝓝 (inner 𝕜 v z))) ∧ ‖v‖ ≤ R := by
  let f (n : ℕ) : WeakDual 𝕜 H := StrongDual.toWeakDual (toDual 𝕜 H (u n))
  have hm n : f n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 H) R := by
    change dist (toDual 𝕜 H (u n)) 0 ≤ R
    simpa using hu n
  obtain ⟨w, hw, φ, hφ, hconv⟩ := WeakDual.isSeqCompact_closedBall 𝕜 H 0 R hm
  refine ⟨φ, (toDual 𝕜 H).symm w.toStrongDual, hφ, fun z => ?_, ?_⟩
  · rw [toDual_symm_apply]
    exact ((WeakDual.eval_continuous z).tendsto w).comp hconv
  · change dist w.toStrongDual 0 ≤ R at hw
    simpa using hw

/-- A bounded sequence in a separable complex Hilbert space has a weakly convergent
subsequence whose limit belongs to the same closed ball. -/
theorem exists_subseq_inner_tendsto_of_norm_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (u : ℕ → H) {R : ℝ} (hu : ∀ n, ‖u n‖ ≤ R) :
    ∃ (φ : ℕ → ℕ) (v : H), StrictMono φ ∧
      (∀ z : H, Tendsto (fun n => inner ℂ (u (φ n)) z) atTop (𝓝 (inner ℂ v z))) ∧ ‖v‖ ≤ R :=
  exists_subseq_inner_tendsto_of_norm_le_over ℂ u hu

end InnerProductSpace
