/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.BoseLattice.Occupation
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# Spectral equation for uniform onsite pairing

## Main results

* `uniform_inverse` solves the diagonal equation for every strictly positive depletion.
* `single_mode` identifies the function with the single-mode squeeze formula.

The spectral equation is meaningful for arbitrary Hermitian hopping. Its
interpretation via a common real orthogonal change of modes requires real hopping.
-/

namespace DFT.Lattice.Bridge.BoseLattice

open Matrix Matrix.Spectral QM.ManyBody.BoseMode
open scoped ComplexOrder
noncomputable section

/-- Twice the inverse hyperbolic cosine, continued linearly to the left of one. -/
def scale (x : ℝ) := 2 * Real.arcosh (max 1 x) + min (x - 1) 0

lemma scale_right {x : ℝ} (hx : 1 ≤ x) : scale x = 2 * Real.arcosh x := by
  simp [scale, max_eq_right hx, min_eq_right (sub_nonneg.mpr hx)]

lemma scale_left {x : ℝ} (hx : x ≤ 1) : scale x = x - 1 := by
  simp [scale, max_eq_left hx, min_eq_left (sub_nonpos.mpr hx), Real.arcosh_zero]

lemma scale_continuous : Continuous scale := by
  have hh : Continuous fun x : ℝ ↦ Real.arcosh (max 1 x) :=
    Real.continuousOn_arcosh.comp_continuous (by fun_prop) (fun x ↦ le_max_left (1 : ℝ) x)
  unfold scale
  fun_prop

lemma scale_mono : StrictMono scale := by
  intro x y h
  rcases le_total 1 x with hx | hx
  · rw [scale_right hx, scale_right (hx.trans h.le)]
    exact mul_lt_mul_of_pos_left
      (Real.strictMonoOn_arcosh (lt_of_lt_of_le zero_lt_one hx)
        (lt_of_lt_of_le zero_lt_one (hx.trans h.le)) h) (by norm_num)
  rw [scale_left hx]
  rcases lt_or_ge 1 y with hy | hy
  · rw [scale_right hy.le]
    linarith [Real.arcosh_pos hy]
  · rw [scale_left hy]
    linarith

lemma scale_surjective : Function.Surjective scale := by
  intro y
  rcases le_total 0 y with h | h
  · obtain ⟨x, hx, he⟩ := Real.arcosh_surjOn
      (show y / 2 ∈ Set.Ici 0 from div_nonneg h (by norm_num))
    exact ⟨x, by rw [scale_right hx, he]; ring⟩
  · exact ⟨y + 1, by rw [scale_left (by linarith)]; ring⟩

/-- Depletion of a stable real normal mode with pair coefficient minus one. -/
def squeezed (x : ℝ) := depletion 1 (scale x)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T A : Matrix ι ι ℂ} {d : ι → ℝ}

lemma stable_iff (hA : A.IsHermitian) :
    (cfc scale A).PosDef ↔ ∀ x ∈ spectrum ℝ A, 1 < x := by
  have hh := (cfc_predicate scale A).isHermitian
  have he : (cfc scale A).PosDef ↔ ∀ y ∈ spectrum ℝ (cfc scale A), 0 < y := by
    rw [hh.posDef_iff_eigenvalues_pos, hh.spectrum_real_eq_range_eigenvalues]
    simp
  have hz : scale 1 = 0 := by rw [scale_left le_rfl, sub_self]
  rw [he, cfc_map_spectrum scale A hA.isSelfAdjoint scale_continuous.continuousOn]
  simp only [Set.forall_mem_image, ← hz, scale_mono.lt_iff_lt]

theorem uniform_inverse (hT : T.IsHermitian) (hd : ∀ i, 0 < d i) :
    ∃! v, (∀ x ∈ spectrum ℝ (field T v), 1 < x) ∧ site (cfc squeezed (field T v)) = d := by
  let f := extended 1 (cutoff 1 d)
  have he := (total_lt zero_lt_one hd).1
  have hc : Continuous f := continuous_extended zero_lt_one he
  have hr (i : ι) : ∃ a b, (f ∘ scale) b < d i ∧ d i < (f ∘ scale) a := by
    obtain ⟨x, y, hu⟩ := interior zero_lt_one hd i
    obtain ⟨a, rfl⟩ := scale_surjective x
    obtain ⟨b, rfl⟩ := scale_surjective y
    exact ⟨a, b, hu⟩
  have eq (v : ι → ℝ) : site (cfc (f ∘ scale) (field T v)) = d ↔
      (∀ x ∈ spectrum ℝ (field T v), 1 < x) ∧ site (cfc squeezed (field T v)) = d := by
    let A := field T v
    have ha := hermitian hT v
    have hf : ContinuousOn (depletion 1) (scale '' spectrum ℝ A) := by
      rw [ha.spectrum_real_eq_range_eigenvalues]
      exact ((Set.finite_range _).image _).continuousOn _
    rw [cfc_comp f scale A ha.isSelfAdjoint hc.continuousOn scale_continuous.continuousOn,
      show squeezed = depletion 1 ∘ scale from rfl,
      cfc_comp (depletion 1) scale A ha.isSelfAdjoint hf scale_continuous.continuousOn,
      ← stable_iff ha]
    exact fit_iff zero_lt_one hd (cfc_predicate scale A).isHermitian
  simp_rw [← eq]
  exact existsUnique_field hT (hc.comp scale_continuous)
    ((decreasing zero_lt_one he).comp_strictMono scale_mono) hr

theorem single_mode {x : ℝ} (hx : 1 < x) :
    ∃ k t : ℝ, 0 < k ∧ 0 < t ∧ t < 1 ∧ k * (1 + t ^ 2) = x ∧
      2 * k * t = 1 ∧ t ^ 2 / (1 - t ^ 2) = squeezed x := by
  let a := Real.exp (Real.arcosh x)
  have ha : 1 < a := Real.one_lt_exp_iff.mpr (Real.arcosh_pos hx)
  have hp : 0 < a := zero_lt_one.trans ha
  have he : x = (a + a⁻¹) / 2 := by
    have hh := Real.cosh_arcosh hx.le
    rw [Real.cosh_eq, Real.exp_neg] at hh
    exact hh.symm
  refine ⟨a / 2, a⁻¹, half_pos hp, inv_pos.mpr hp, inv_lt_one_of_one_lt₀ ha, ?_, ?_, ?_⟩
  · rw [he]
    field_simp
  · field_simp
  · rw [squeezed, scale_right hx.le, depletion, one_mul, two_mul, Real.exp_add]
    change a⁻¹ ^ 2 / (1 - a⁻¹ ^ 2) = (a * a - 1)⁻¹
    have hh : 0 < a ^ 2 - 1 := by nlinarith
    have hl := inv_lt_one_of_one_lt₀ (show 1 < a ^ 2 by linarith)
    rw [← sq, inv_pow, div_eq_iff (sub_pos.mpr hl).ne']
    field_simp

end
end DFT.Lattice.Bridge.BoseLattice
