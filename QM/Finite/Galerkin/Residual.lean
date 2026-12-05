/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Finite.Galerkin.Spectral

/-!
# Residual bounds for Hermitian eigenvalues

## Main results

* `temple` encloses the ground energy from the trial residual and a lower bound on
  the excited energies.
* `kato_temple` gives a two-sided enclosure for the only distinct energy in a gap.
-/

namespace QM.Finite.Galerkin

open Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {H : E →ₗ[ℂ] E}

/-- If the spectral polynomial is nonnegative, so is its expectation. Centering at the
trial energy expresses that expectation using the residual and the two endpoints. -/
private lemma residual_polynomial (hH : H.IsSymmetric) (u : E) (hu : ‖u‖ = 1) (c d : ℝ)
    (hp : ∀ i, 0 ≤ (level hH i - c) * (level hH i - d)) :
    0 ≤ ‖H u - (energy H u : ℂ) • u‖ ^ 2 + (energy H u - c) * (energy H u - d) := by
  let μ := energy H u
  let w (i : Fin (finrank ℂ E)) := ‖(eigenbasis hH).repr u i‖ ^ 2
  have hw : ∑ i, w i = 1 := by simpa [w, hu] using mass_sum hH u
  have he : ∑ i, level hH i * w i = μ := (energy_sum hH u).symm
  have h : 0 ≤ ∑ i, (level hH i - c) * (level hH i - d) * w i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have expand (t v : ℝ) : (t - c) * (t - d) * v =
      (t - μ) ^ 2 * v + (2 * μ - c - d) * (t * v) + (c * d - μ ^ 2) * v := by ring
  simp only [expand, Finset.sum_add_distrib, ← Finset.mul_sum, he, hw, mul_one] at h
  rw [residual_sum hH]
  change 0 ≤ ∑ i, (level hH i - μ) ^ 2 * w i + (μ - c) * (μ - d)
  linarith only [h]

/-- Temple's enclosure, with a possibly degenerate ground energy. -/
theorem temple [Nontrivial E] (hH : H.IsSymmetric) (u : E) (hu : ‖u‖ = 1) {b : ℝ}
    (hb : energy H u < b) (hgap : ∀ i, lowest hH < level hH i → b ≤ level hH i) :
    energy H u - ‖H u - (energy H u : ℂ) • u‖ ^ 2 / (b - energy H u) ≤ lowest hH ∧
    lowest hH ≤ energy H u := by
  have hp := residual_polynomial hH u hu (lowest hH) b fun i => by
    rcases (lowest_le_level hH i).eq_or_lt with he | he
    · simp [he]
    · exact mul_nonneg (sub_nonneg.mpr he.le) (sub_nonneg.mpr (hgap i he))
  constructor
  · rw [sub_le_comm, le_div_iff₀ (sub_pos.mpr hb)]
    nlinarith only [hp]
  · simpa [hu] using le_energy_of_support hH u _ (fun i _ => lowest_le_level hH i)

/-- Kato--Temple bounds for a single distinct eigenvalue in the open interval.
The residual does not require the eigenvector or the spectral weights as input. -/
theorem kato_temple (hH : H.IsSymmetric) (u : E) (hu : ‖u‖ = 1) {a b : ℝ}
    (ha : a < energy H u) (hb : energy H u < b) (j : Fin (finrank ℂ E))
    (hj : level hH j ∈ Set.Ioo a b)
    (hgap : ∀ i, level hH i ∈ Set.Ioo a b → level hH i = level hH j) :
    energy H u - ‖H u - (energy H u : ℂ) • u‖ ^ 2 / (b - energy H u) ≤ level hH j ∧
    level hH j ≤ energy H u + ‖H u - (energy H u : ℂ) • u‖ ^ 2 / (energy H u - a) := by
  have outside (i : Fin (finrank ℂ E)) :
      level hH i ≤ a ∨ level hH i = level hH j ∨ b ≤ level hH i := by
    by_cases h₁ : a < level hH i
    · by_cases h₂ : level hH i < b
      · exact Or.inr (Or.inl (hgap i ⟨h₁, h₂⟩))
      · exact Or.inr (Or.inr (le_of_not_gt h₂))
    · exact Or.inl (le_of_not_gt h₁)
  have hlo := residual_polynomial hH u hu (level hH j) b fun i => by
    rcases outside i with h | h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hj.1]) (by linarith)
    · simp [h]
    · exact mul_nonneg (by linarith [hj.2]) (by linarith)
  have hhi := residual_polynomial hH u hu a (level hH j) fun i => by
    rcases outside i with h | h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [hj.1])
    · simp [h]
    · exact mul_nonneg (by linarith) (by linarith [hj.2])
  constructor
  · rw [sub_le_comm, le_div_iff₀ (sub_pos.mpr hb)]
    nlinarith only [hlo]
  · rw [← sub_le_iff_le_add', le_div_iff₀ (sub_pos.mpr ha)]
    nlinarith only [hhi]

end QM.Finite.Galerkin
