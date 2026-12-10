/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Dispersion.Hamaker

/-!
# Retarded reflection at a planar vacuum–dielectric interface

The scalar matching equations use unit incident tangential electric field for TE
and unit incident tangential magnetic field for TM. The medium is nonmagnetic.

## Main results

* `DielectricInterface.te_matching_iff` and `DielectricInterface.tm_matching_iff`
  characterize all solutions to the matching equations.
* `DielectricInterface.reflection_bounds` gives the signs and strict outer bounds.
* `DielectricInterface.static_reflections` identifies the zero-frequency amplitudes.
-/

namespace QM.Dispersion

/-- A nonzero imaginary-frequency mode and the relative permittivity at that frequency. -/
structure DielectricInterface where
  q : ℝ
  ξ : ℝ
  c : ℝ
  ε : ℝ
  q_nonneg : 0 ≤ q
  ξ_nonneg : 0 ≤ ξ
  mode_nonzero : q ≠ 0 ∨ ξ ≠ 0
  c_pos : 0 < c
  ε_ge_one : 1 ≤ ε

namespace DielectricInterface

variable (i : DielectricInterface)

/-- Vacuum decay constant. -/
noncomputable def vacuumDecay : ℝ := Real.sqrt (i.q ^ 2 + (i.ξ / i.c) ^ 2)

/-- Decay constant in the dielectric. -/
noncomputable def materialDecay : ℝ := Real.sqrt (i.q ^ 2 + i.ε * (i.ξ / i.c) ^ 2)

/-- TE electric-field reflection amplitude. -/
noncomputable def teReflection : ℝ :=
  (i.vacuumDecay - i.materialDecay) / (i.vacuumDecay + i.materialDecay)

/-- TM magnetic-field reflection amplitude. -/
noncomputable def tmReflection : ℝ :=
  (i.ε * i.vacuumDecay - i.materialDecay) / (i.ε * i.vacuumDecay + i.materialDecay)

private lemma vacuum_pos : 0 < i.vacuumDecay := by
  apply Real.sqrt_pos.2
  rcases i.mode_nonzero with h | h
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (div_ne_zero h i.c_pos.ne'))

private lemma vacuum_le_material : i.vacuumDecay ≤ i.materialDecay := by
  apply Real.sqrt_le_sqrt
  linarith [mul_nonneg (sub_nonneg.mpr i.ε_ge_one) (sq_nonneg (i.ξ / i.c))]

private lemma material_le_scaled : i.materialDecay ≤ i.ε * i.vacuumDecay := by
  have he := i.ε_ge_one
  have he0 : 0 ≤ i.ε := by linarith
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg he0 i.vacuum_pos.le)).mp
  change (Real.sqrt (i.q ^ 2 + i.ε * (i.ξ / i.c) ^ 2)) ^ 2 ≤
    (i.ε * Real.sqrt (i.q ^ 2 + (i.ξ / i.c) ^ 2)) ^ 2
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have he2 : i.ε ≤ i.ε ^ 2 := by nlinarith [mul_nonneg he0 (sub_nonneg.mpr he)]
  nlinarith [mul_nonneg (sub_nonneg.mpr (he.trans he2)) (sq_nonneg i.q),
    mul_nonneg (sub_nonneg.mpr he2) (sq_nonneg (i.ξ / i.c))]

private lemma matching_iff {k b : ℝ} (hk : 0 < k) (hb : 0 < b) (r t : ℝ) :
    (1 + r = t ∧ k * (1 - r) = b * t) ↔
      r = (k - b) / (k + b) ∧ t = 1 + r := by
  rw [eq_div_iff (add_pos hk hb).ne']
  constructor <;> rintro ⟨h, h'⟩
  · subst t
    exact ⟨by linarith only [h'], rfl⟩
  · subst t
    exact ⟨rfl, by linarith only [h]⟩

theorem te_matching_iff (r t : ℝ) :
    (1 + r = t ∧ i.vacuumDecay * (1 - r) = i.materialDecay * t) ↔
      r = i.teReflection ∧ t = 1 + r :=
  matching_iff i.vacuum_pos (i.vacuum_pos.trans_le i.vacuum_le_material) r t

theorem tm_matching_iff (r t : ℝ) :
    (1 + r = t ∧ i.vacuumDecay * (1 - r) = (i.materialDecay / i.ε) * t) ↔
      r = i.tmReflection ∧ t = 1 + r := by
  have he : 0 < i.ε := lt_of_lt_of_le zero_lt_one i.ε_ge_one
  have hm := i.vacuum_pos.trans_le i.vacuum_le_material
  rw [matching_iff i.vacuum_pos (div_pos hm he)]
  have hden := add_pos (mul_pos he i.vacuum_pos) hm
  have hb := add_pos i.vacuum_pos (div_pos hm he)
  unfold tmReflection
  field_simp

theorem reflection_bounds :
    (-1 < i.teReflection ∧ i.teReflection ≤ 0) ∧
      (0 ≤ i.tmReflection ∧ i.tmReflection < 1) := by
  have hk := i.vacuum_pos
  have hkm := i.vacuum_le_material
  have hm := hk.trans_le hkm
  have hε := lt_of_lt_of_le zero_lt_one i.ε_ge_one
  have hs := i.material_le_scaled
  have hd := add_pos hk hm
  have hd' := add_pos (mul_pos hε hk) hm
  exact ⟨⟨(lt_div_iff₀ hd).2 (by linarith), div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le⟩,
    ⟨div_nonneg (by linarith) hd'.le, (div_lt_one hd').2 (by linarith)⟩⟩

theorem static_reflections (hξ : i.ξ = 0) :
    i.teReflection = 0 ∧ i.tmReflection = HalfSpacePair.reflection i.ε := by
  have hq : i.q ≠ 0 := i.mode_nonzero.resolve_right (by simp [hξ])
  simp only [teReflection, tmReflection, vacuumDecay, materialDecay, hξ, zero_div,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
    Real.sqrt_sq i.q_nonneg, sub_self, zero_div, true_and, HalfSpacePair.reflection]
  rw [← sub_one_mul, ← add_one_mul]
  exact mul_div_mul_right _ _ hq

end DielectricInterface
end QM.Dispersion
