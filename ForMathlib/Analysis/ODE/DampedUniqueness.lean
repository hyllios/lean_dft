/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import ForMathlib.Analysis.ODE.EnergyBounds
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Uniqueness for damped second-order equations by an energy argument

The mechanism of Lemma 3.10 of Lauritsen–Lewin–Oldenburg (arXiv:2611.22942): the density mismatch
`h = ρ_Ψ - ρ` satisfies `∂ₜ²h = -Δ²h + 2∇·(h∇V_Ψ) + 2∇·(ρ_Ψ∇∂ₜh)` with `h(0) = ∂ₜh(0) = 0`, and the
energy `⟨h, (1 + Δ²) h⟩ + ‖∂ₜh‖²` satisfies a Grönwall inequality because the damping term
`2∇·(ρ_Ψ∇·) = -2K_{ρ_Ψ} ≤ 0` has a sign and can be dropped.

Here the same argument is proved for `h'' = -A h + B(t) h - K(t) h'` in a real inner product space,
with `A` bounded, symmetric and nonnegative, `K(t)` nonnegative, and `B(t)` controlled by the energy
norm: `|⟨y, B(t) x⟩| ≤ β ‖y‖ √(‖x‖² + ⟨A x, x⟩)`. (The paper's `A = Δ²` is unbounded; there the
differentiation of the energy is supplied by the Lions–Magenes theorem.)

## Main results

* `ForMathlib.damped_energy_deriv_le`: the energy derivative bound.
* `ForMathlib.damped_unique`: `h(0) = h'(0) = 0` forces `h ≡ 0` on `[0, T]`.
-/

namespace ForMathlib

open Set RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The pointwise energy inequality: with `E = ‖x‖² + ⟨A x, x⟩ + ‖y‖²` and the energy derivative
`2⟨y, x⟩ + 2⟨y, b⟩ - 2⟨K y, y⟩`, where `|⟨y, b⟩| ≤ β ‖y‖ √(‖x‖² + ⟨A x, x⟩)` and `⟨K y, y⟩ ≥ 0`,
the derivative is at most `(1 + β) E`. -/
theorem damped_energy_deriv_le {A K : H →L[ℝ] H} (hA : ∀ z, 0 ≤ ⟪A z, z⟫) (hK : ∀ z, 0 ≤ ⟪K z, z⟫)
    {β : ℝ} (hβ : 0 ≤ β) (x y b : H) (hb : |⟪y, b⟫| ≤ β * ‖y‖ * √(‖x‖ ^ 2 + ⟪A x, x⟫)) :
    2 * ⟪y, x⟫ + 2 * ⟪y, b⟫ - 2 * ⟪K y, y⟫ ≤ (1 + β) * (‖x‖ ^ 2 + ⟪A x, x⟫ + ‖y‖ ^ 2) := by
  set s := ‖x‖ ^ 2 + ⟪A x, x⟫ with hs_def
  have hs0 : 0 ≤ s := add_nonneg (sq_nonneg _) (hA x)
  have hxs : ‖x‖ ^ 2 ≤ s := le_add_of_nonneg_right (hA x)
  have h1 : ⟪y, x⟫ ≤ ‖y‖ * ‖x‖ := real_inner_le_norm y x
  have h2 : 2 * (‖y‖ * ‖x‖) ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  have hsq : √s ^ 2 = s := Real.sq_sqrt hs0
  have h3 : ⟪y, b⟫ ≤ β * ‖y‖ * √s := (le_abs_self _).trans hb
  have h4 : 2 * (‖y‖ * √s) ≤ ‖y‖ ^ 2 + s := by nlinarith [sq_nonneg (‖y‖ - √s)]
  have h5 : 2 * (β * ‖y‖ * √s) ≤ β * (‖y‖ ^ 2 + s) := by
    have := mul_le_mul_of_nonneg_left h4 hβ
    linarith [show 2 * (β * ‖y‖ * √s) = β * (2 * (‖y‖ * √s)) by ring]
  have h6 := hK y
  nlinarith

/-- Uniqueness for the damped equation `h'' = -A h + B(t) h - K(t) h'` (abstract Lemma 3.10). -/
theorem damped_unique {A : H →L[ℝ] H} (hA : ∀ z, 0 ≤ ⟪A z, z⟫) (hAs : ∀ z w, ⟪A z, w⟫ = ⟪z, A w⟫)
    {B K : ℝ → H →L[ℝ] H} {β T : ℝ} (hβ : 0 ≤ β)
    (hB : ∀ t ∈ Icc 0 T, ∀ x y, |⟪y, B t x⟫| ≤ β * ‖y‖ * √(‖x‖ ^ 2 + ⟪A x, x⟫))
    (hK : ∀ t ∈ Icc 0 T, ∀ z, 0 ≤ ⟪K t z, z⟫)
    {h h' h'' : ℝ → H}
    (hh : ∀ t ∈ Icc 0 T, HasDerivWithinAt h (h' t) (Icc 0 T) t)
    (hh' : ∀ t ∈ Icc 0 T, HasDerivWithinAt h' (h'' t) (Icc 0 T) t)
    (heq : ∀ t ∈ Icc 0 T, h'' t = -A (h t) + B t (h t) - K t (h' t))
    (h0 : h 0 = 0) (h0' : h' 0 = 0) :
    ∀ t ∈ Icc 0 T, h t = 0 := by
  intro t ht
  set E : ℝ → ℝ := fun s => ‖h s‖ ^ 2 + ⟪A (h s), h s⟫ + ‖h' s‖ ^ 2 with hE_def
  set E' : ℝ → ℝ := fun s =>
    2 * ⟪h s, h' s⟫ + (⟪A (h s), h' s⟫ + ⟪A (h' s), h s⟫) + 2 * ⟪h' s, h'' s⟫ with hE'_def
  have hAh : ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun s => A (h s)) (A (h' s)) (Icc 0 T) s :=
    fun s hs => A.hasFDerivAt.comp_hasDerivWithinAt s (hh s hs)
  have hEd : ∀ s ∈ Icc 0 T, HasDerivWithinAt E (E' s) (Icc 0 T) s := fun s hs =>
    (((hh s hs).norm_sq).add ((hAh s hs).inner ℝ (hh s hs))).add (hh' s hs).norm_sq
  have hbd : ∀ s ∈ Icc 0 T, E' s ≤ (1 + β) * E s := by
    intro s hs
    have key := damped_energy_deriv_le hA (hK s hs) hβ (h s) (h' s) (B s (h s)) (hB s hs _ _)
    have e1 : ⟪A (h s), h' s⟫ = ⟪h' s, A (h s)⟫ := real_inner_comm _ _
    have e2 : ⟪A (h' s), h s⟫ = ⟪h' s, A (h s)⟫ := hAs _ _
    have e3 : ⟪h' s, h'' s⟫ =
        -⟪h' s, A (h s)⟫ + ⟪h' s, B s (h s)⟫ - ⟪h' s, K s (h' s)⟫ := by
      rw [heq s hs, inner_sub_right, inner_add_right, inner_neg_right]
    have e4 : ⟪h' s, K s (h' s)⟫ = ⟪K s (h' s), h' s⟫ := real_inner_comm _ _
    have e5 : ⟪h s, h' s⟫ = ⟪h' s, h s⟫ := real_inner_comm _ _
    simp only [hE'_def, hE_def]
    rw [e1, e2, e3, e4, e5]
    linarith
  have hEd' : ∀ s ∈ Ico 0 T, HasDerivWithinAt E (E' s) (Ici s) s := fun s hs =>
    (hEd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1))
  have hEc : ContinuousOn E (Icc 0 T) := fun s hs => (hEd s hs).continuousWithinAt
  have hnn : ∀ s ∈ Icc 0 T, 0 ≤ E s := fun s _ =>
    add_nonneg (add_nonneg (sq_nonneg _) (hA (h s))) (sq_nonneg _)
  have h0E : E 0 = 0 := by simp [hE_def, h0, h0']
  have hz := eq_zero_of_deriv_le_mul hEc hEd' (fun s hs => hbd s (Ico_subset_Icc_self hs))
    hnn h0E t ht
  have hsq : ‖h t‖ ^ 2 = 0 := by
    have := hA (h t)
    have := sq_nonneg ‖h' t‖
    have := sq_nonneg ‖h t‖
    simp only [hE_def] at hz
    linarith
  simpa using hsq

end ForMathlib
