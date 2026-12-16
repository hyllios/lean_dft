/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Natural.Root
import DFT.Lattice.Bridge.Natural.Search

/-!
# Comparing the square-root functional with both exact searches

On the curved region the difference from the pure functional
is explicit. On the flat regions compare directly with the
absolute imbalance to retain a strict estimate for biased data.

## Main results

* `pure_difference` gives the error against the pure search.
* `comparison` orders the three functionals and characterizes exactness.
-/

namespace DFT.Lattice.Bridge.Natural

noncomputable section
open Real Matrix
open scoped ComplexConjugate

variable {x z : ℝ}

lemma root_fraction (hr : R x z ≤ 1) :
    R x z/(2*(1+gap x z)) = low x z := by
  have hp := gap_nonneg x z
  rw [div_eq_iff (by positivity)]
  change R x z = (1-gap x z)/2 * _
  linarith [gap_sq hr]

lemma pure_difference (hr : R x z ≤ 1) :
    R x z*(pureCost x z-muller x z) = z^2*(1-R x z) := by
  rcases (R_pos x z).eq_or_lt with hp|hp
  · have hz : z = 0 := by unfold R at hp; nlinarith [sq_nonneg x]
    rw [← hp,hz]
    ring
  rw [pureCost,muller,← root_fraction hr]
  field_simp [hp.ne']
  ring

lemma ensemble_le_pure (hr : R x z ≤ 1) : ensembleCost x z ≤ pureCost x z := by
  obtain ⟨hs,hc⟩ := attained hr
  have hh : (single _ hs.1).fits x z := by simpa only [Mix.fits,single_avg] using hs.2
  have he := Mix.bound hh
  rw [single_avg,hc] at he
  exact he

lemma flat_strict (hr : R x z < 1) (he : R x z ≤ edge z) (hz : z ≠ 0) :
    muller x z < |z| := by
  have hp : 0 < gap x z := sqrt_pos.mpr (sub_pos.mpr hr)
  unfold R edge at he
  rw [muller]
  by_cases hx : x = 0
  · have hl : |z| < 1 := by unfold R at hr; nlinarith [sq_abs z,sq_nonneg x]
    simp only [hx,zero_pow (by decide : 2 ≠ 0),zero_div,add_zero]
    nlinarith [sq_abs z,abs_pos.mpr hz]
  have hh := div_lt_div_of_pos_left (sq_pos_of_ne_zero hx)
    (show (0 : ℝ) < 2 by norm_num) (show 2 < 2*(1+gap x z) by linarith)
  linarith

theorem comparison (hr : R x z ≤ 1) :
    muller x z ≤ ensembleCost x z ∧ ensembleCost x z ≤ pureCost x z ∧
    (muller x z < ensembleCost x z ↔ z ≠ 0 ∧ R x z < 1) := by
  have hu := ensemble_le_pure hr
  have hi : z ≠ 0 ∧ R x z < 1 → muller x z < ensembleCost x z := by
    rintro ⟨hz,hh⟩
    rcases le_total (R x z) (edge z) with he|he
    · rw [ensembleCost,ite_eq_left he]
      exact flat_strict hh he hz
    rw [contact hr he,← sub_pos]
    have hp := mul_pos (sq_pos_of_ne_zero hz) (sub_pos.mpr hh)
    rw [← pure_difference hr] at hp
    exact pos_of_mul_pos_right hp (R_pos x z)
  by_cases h : z ≠ 0 ∧ R x z < 1
  · exact ⟨(hi h).le,hu,fun _ => h,hi⟩
  have hz : z = 0 ∨ R x z = 1 := by
    by_cases he : z = 0
    · exact Or.inl he
    exact Or.inr (hr.eq_or_lt.resolve_right (fun hl => h ⟨he,hl⟩))
  have he : edge z ≤ R x z := by
    rcases hz with hh|hh
    · rw [hh]
      simpa [edge] using R_pos x 0
    rw [hh]
    exact edge_le z
  have hd : muller x z = pureCost x z := by
    rcases (R_pos x z).eq_or_lt with hp|hp
    · have h0 : z = 0 := by unfold R at hp; nlinarith [sq_nonneg x]
      have h1 : x = 0 := by unfold R at hp; nlinarith [sq_nonneg z]
      simp [h0,h1,muller,pureCost]
    have hf := pure_difference hr
    have hg : z^2*(1-R x z) = 0 := by rcases hz with h0|h0 <;> simp [h0]
    rw [hg] at hf
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left hp.ne')).symm
  rw [contact hr he,hd]
  simp [h]

end

end DFT.Lattice.Bridge.Natural
