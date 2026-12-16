/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.ManyBody.Bose.Hubbard.Transitions
import QM.ManyBody.Bose.Hubbard.Stationary

/-!
# Uniform depletion bound from two stationary tests

## Main results

* `local_bound` excludes vanishing depletion at any fixed positive repulsion
  below unit filling. Neither a gap nor a bound on chemical potential is required.
-/

noncomputable section

namespace QM.ManyBody.Bose.Hubbard

open Matrix Filter Topology Real
open scoped ComplexOrder

variable {ι : Type} [Fintype ι]

/-- Local diagonal energy plus bath, coupled to the distinguished site by F. -/
def coupled (V A F : Op ι) := V - Aᴴ * F - Fᴴ * A

/-- Local commutator data for a transition B to the empty state.
C is the preceding transition and ε the onsite energy difference. -/
structure Test (V A F B C : Op ι) (ε r : ℝ) : Prop where
  bound : Transition B
  prev : Transition C
  lower : A * B = 0
  raise : B * Aᴴ = r • C
  diag : B * V - V * B = ε • B
  right : B * F = F * B
  left : B * Fᴴ = Fᴴ * B
  step : C * A = B

variable {V A F P B C : Op ι} {ρ z f U μ ε r : ℝ} {s : State ι}

lemma Test.identity (t : Test V A F B C ε r) :
    B * coupled V A F - coupled V A F * B =
      ε • B - r • (C * F) + Aᴴ * (B * F) - Fᴴ * (B * A) := by
  unfold coupled
  rw [← t.diag, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
    ← Matrix.mul_assoc B Aᴴ, t.raise, Matrix.smul_mul, ← Matrix.mul_assoc B Fᴴ, t.left,
    Matrix.mul_assoc Fᴴ B, Matrix.mul_assoc Aᴴ F, ← t.right, Matrix.mul_assoc Fᴴ A, t.lower,
    Matrix.mul_zero]
  abel

lemma Test.equation (t : Test V A F B C ε r)
    (hs : s.mean (B * coupled V A F - coupled V A F * B) = 0) :
    ε * s.mean B = r * s.mean (C * F) + (s.pair F (B * A) - s.pair A (B * F)) := by
  rw [t.identity, State.mean_sub, State.mean_add, State.mean_sub,
    State.mean_smul, State.mean_smul] at hs
  unfold State.pair
  linarith

variable [DecidableEq ι]

theorem local_bound (h : Data s A F ρ z f) (hr : 0 < ρ) (hu : 0 < U)
    (hp : 1 - ρ ≤ s.mean P)
    (t : Test V A F B P (-μ) 1) (u : Test V A F C B (U - 2 * μ) 2)
    (hs : s.mean (B * coupled V A F - coupled V A F * B) = 0)
    (ht : s.mean (C * coupled V A F - coupled V A F * C) = 0) :
    floorBound U ρ ≤ ρ - z ^ 2 := by
  have h₁ := h.recurrence t.prev
  have h₂ := h.recurrence t.bound
  rw [t.step] at h₁
  rw [u.step] at h₂
  refine Moments.lower (μ := μ) (p := s.mean P) (b := s.mean B) (c := s.mean C)
    (f := f) ⟨h.low, h.amplitude_le, h.amplitude_sq, h.field, hp, t.prev.mean s,
      t.bound.mean s, u.bound.mean s, h₁, h₂, ?_, ?_⟩ hu hr
  · rw [t.equation hs]
    have he := h.exchange t.bound
    have hn := h.neighbour t.prev
    simp only [abs_le] at he hn ⊢
    constructor <;> linarith
  · rw [u.equation ht]
    have he := h.exchange u.bound
    have hn := h.neighbour t.bound
    simp only [abs_le] at he hn ⊢
    constructor <;> linarith

end QM.ManyBody.Bose.Hubbard
