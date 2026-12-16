/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.Torus.Grid.Functional
import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# Cost convergence at densities with bounded supporting fields

Only the lower bound and recovery sequence of the variational
limit are used. The supports may be approximate, and no
convexity of the pure-state functional is assumed.

## Main results

* `cost_limit` proves that represented densities form a recovery sequence.
-/

namespace DFT.Continuum.Torus.Grid.Inverse

noncomputable section
open Filter Topology
open scoped ENNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {A : ℕ → X → ℝ≥0∞} {F : X → ℝ≥0∞}
variable {r : ℕ → X} {ρ : X} {v : ℕ → WeakDual ℝ X} {ε : ℕ → ℝ} {C : ℝ}

def Fit (F : X → ℝ≥0∞) (ρ : X) (v : WeakDual ℝ X) (ε : ℝ) :=
  F ρ ≠ ∞ ∧ ∀ σ, F σ ≠ ∞ → (F ρ).toReal + v (ρ-σ) ≤ (F σ).toReal + ε

structure Approximation (A : ℕ → X → ℝ≥0∞) (F : X → ℝ≥0∞) : Prop where
  lower : ∀ (ρ : X) (r : ℕ → X), Tendsto r atTop (𝓝 ρ) →
    F ρ ≤ liminf (fun b => A b (r b)) atTop
  recover : ∀ ρ, ∃ r : ℕ → X, Tendsto r atTop (𝓝 ρ) ∧
    Tendsto (fun b => A b (r b)) atTop (𝓝 (F ρ))

lemma bounded_pairing (hb : ∀ b, ‖(v b).toStrongDual‖ ≤ C)
    (b : ℕ) (x : X) : |v b x| ≤ C*‖x‖ := by
  rw [← Real.norm_eq_abs]
  exact ((v b).toStrongDual.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (hb b) (norm_nonneg _))

variable (h : Approximation A F) (hr : Tendsto r atTop (𝓝 ρ)) (hf : F ρ ≠ ∞)
    (hb : ∀ b, ‖(v b).toStrongDual‖ ≤ C) (he : Tendsto ε atTop (𝓝 0))
    (hv : ∀ b, Fit (A b) (r b) (v b) (ε b))
include h hr hf hb he hv

theorem cost_limit : Tendsto (fun b => A b (r b)) atTop (𝓝 (F ρ)) := by
  obtain ⟨s,hs,hs'⟩ := h.recover ρ
  refine tendsto_order.mpr ⟨fun a ha =>
    eventually_lt_of_lt_liminf (ha.trans_le (h.lower ρ r hr)),fun a ha => ?_⟩
  have hp := (((ENNReal.tendsto_toReal hf).comp hs').add he).add
    ((hr.sub hs).norm.const_mul C)
  rw [sub_self,norm_zero,mul_zero,add_zero,add_zero] at hp
  have hq := ENNReal.tendsto_ofReal hp
  rw [ENNReal.ofReal_toReal hf] at hq
  filter_upwards [hq.eventually (gt_mem_nhds ha),
    hs'.eventually (gt_mem_nhds (lt_top_iff_ne_top.mpr hf))] with b ht hu
  refine lt_of_le_of_lt ?_ ht
  change A b (r b) ≤ ENNReal.ofReal ((A b (s b)).toReal + ε b + C*‖r b-s b‖)
  rw [← ENNReal.ofReal_toReal (hv b).1]
  apply ENNReal.ofReal_le_ofReal
  linarith [(hv b).2 (s b) hu.ne,(abs_le.mp (bounded_pairing hb b (r b-s b))).1]

end

end DFT.Continuum.Torus.Grid.Inverse
