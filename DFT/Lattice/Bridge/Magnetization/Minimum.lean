/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Magnetization.Family

/-!
# Exact crossing conditions for the Hubbard dimer

A nonzero component can occur only on a level attaining the
ground energy. In particular the two polarized components
cannot occur together when the hopping is nonzero.

## Main results

* `ground` gives all normalized ground states.
* `attained` realizes the lower bound at every pair of fields.
-/

namespace DFT.Lattice.Bridge.Magnetization

noncomputable section
open Real SpinBreaking
open scoped ComplexConjugate

variable {t U h g : ℝ} {s : Sector}

theorem ground (ht : 0 < t) (hu : 0 < U) (hs : s.unit) :
    energy s t U h g = -edge t U h g ↔
      (∃ z, s = family t U h z s.p s.q) ∧
      (edge t U h g = binding t U h ∨ middle s = 0) ∧
      (edge t U h g = g ∨ s.p = 0) ∧ (edge t U h g = -g ∨ s.q = 0) := by
  obtain ⟨ha,hb,hc⟩ := coefficients t U h g
  have hd := loss_nonneg ht hu s h
  have hh := middle_nonneg s
  rw [← add_eq_zero_iff_eq_neg,excess ht hu hs,
    add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
    add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
    add_eq_zero_iff_of_nonneg hd (by positivity),loss_zero ht hu]
  simp only [mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg,sq_eq_zero_iff,
    norm_eq_zero,and_assoc]

lemma zero_mass (t U h : ℝ) (p q : ℂ) : middle (family t U h 0 p q) = 0 := by
  simp [family_mass]

theorem attained (ht : 0 < t) (hu : 0 < U) (h g : ℝ) :
    ∃ s : Sector, s.unit ∧ energy s t U h g = -edge t U h g := by
  rcases le_total |g| (binding t U h) with ha|ha
  · obtain ⟨s,hs,he⟩ := ground_exists ht hu h
    obtain ⟨z,rfl⟩ := (ground_iff ht hu hs).mp he
    exact ⟨_,hs,(ground ht hu hs).mpr
      ⟨⟨z,rfl⟩,.inl (max_eq_left ha),.inr rfl,.inr rfl⟩⟩
  have he : edge t U h g = |g| := max_eq_right ha
  rcases le_total 0 g with hg|hg
  · have hs : (family t U h 0 1 0).unit := by simp [family_unit]
    exact ⟨_,hs,(ground ht hu hs).mpr ⟨⟨0,rfl⟩,.inr (zero_mass _ _ _ _ _),
      .inl (he.trans (abs_of_nonneg hg)),.inr rfl⟩⟩
  have hs : (family t U h 0 0 1).unit := by simp [family_unit]
  exact ⟨_,hs,(ground ht hu hs).mpr ⟨⟨0,rfl⟩,.inr (zero_mass _ _ _ _ _),
    .inr rfl,.inl (he.trans (abs_of_nonpos hg))⟩⟩

theorem plateau (ht : 0 < t) (hu : 0 < U) (hs : s.unit)
    (hg : |g| < binding t U h) :
    energy s t U h g = -edge t U h g ↔ ∃ z, s = fieldRay t U h z := by
  have he : edge t U h g = binding t U h := max_eq_left hg.le
  rw [ground ht hu hs, he]
  constructor
  · rintro ⟨⟨z,hz⟩,_,hp,hq⟩
    rw [hp.resolve_left (ne_of_gt ((le_abs_self g).trans_lt hg)),
      hq.resolve_left (ne_of_gt ((neg_le_abs g).trans_lt hg))] at hz
    exact ⟨z,hz⟩
  rintro ⟨z,rfl⟩
  exact ⟨⟨z,rfl⟩,.inl rfl,.inr rfl,.inr rfl⟩

end

end DFT.Lattice.Bridge.Magnetization
