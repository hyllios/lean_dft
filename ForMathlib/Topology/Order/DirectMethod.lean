/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Filter.Extr
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The direct method of the calculus of variations

A real function bounded below on a nonempty set attains its infimum there as soon as every
sequence in the set with bounded values has a subsequence along which the function is lower
semicontinuous at some point of the set.

## Main results

* `exists_isMinOn_of_subseq`.
-/

open Filter

/-- **The direct method.** If every sequence `u` in `S` with bounded values `f (u k)` has a
subsequence `u ∘ φ` and a point `x ∈ S` with `f x ≤ liminf f (u (φ k))` (in the form:
`f x ≤ L` whenever eventually `f (u (φ k)) ≤ L + ε` for every `ε > 0`), then `f` attains its
minimum on `S`. -/
theorem exists_isMinOn_of_subseq {α : Type*} {S : Set α} (hS : S.Nonempty) (f : α → ℝ)
    (hb : BddBelow (f '' S))
    (hcpt : ∀ u : ℕ → α, (∀ k, u k ∈ S) → (∃ M, ∀ k, f (u k) ≤ M) →
      ∃ x ∈ S, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ L : ℝ, (∀ ε > 0, ∀ᶠ k in atTop, f (u (φ k)) ≤ L + ε) → f x ≤ L) :
    ∃ x ∈ S, IsMinOn f S x := by
  set E := sInf (f '' S)
  have hne : (f '' S).Nonempty := hS.image f
  have hseq : ∀ k : ℕ, ∃ y ∈ S, f y < E + 1 / ((k : ℝ) + 1) := fun k => by
    obtain ⟨_, ⟨y, hy, rfl⟩, h⟩ := exists_lt_of_csInf_lt hne
      (lt_add_of_pos_right E (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
    exact ⟨y, hy, h⟩
  choose u hu huE using hseq
  have hle1 : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ 1 := fun k => by
    rw [div_le_one (by positivity)]; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  obtain ⟨x, hx, φ, hφ, hlim⟩ :=
    hcpt u hu ⟨E + 1, fun k => (huE k).le.trans (by linarith [hle1 k])⟩
  have hxE : f x ≤ E := hlim E fun ε hε => by
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop K] with k hk
    have h2 : 1 / ((φ k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) := by
      gcongr; exact_mod_cast hk.trans (hφ.id_le k)
    linarith [huE (φ k)]
  exact ⟨x, hx, isMinOn_iff.2 fun y hy => hxE.trans (csInf_le hb ⟨y, hy, rfl⟩)⟩
