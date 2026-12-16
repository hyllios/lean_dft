/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Magnetization.Range
import DFT.Lattice.Bridge.Magnetization.Response

/-!
# The boundary of the attainable spin diamond

All interior spin pairs occur. Of the boundary only the two
fully polarized vertices survive. At a fractional nonzero total
spin, both field components are determined.

## Main results

* `diamond` gives the exact range of the two applied fields.
* `fields` identifies both fields away from the plateau and saturation.
* `unpolarized` and `saturated` give the remaining field ambiguities.
-/

namespace DFT.Lattice.Bridge.Magnetization

noncomputable section
open Real SpinBreaking
open scoped ComplexConjugate

variable {t U h g : ℝ} {s : Sector}

variable {M m k f : ℝ} (ht : 0 < t) (hu : 0 < U)
include ht hu

theorem unpolarized :
    Reports t U h g 0 (staggered t U k) ↔ h = k ∧ |g| ≤ binding t U h := by
  rw [range_iff ht hu]
  simp [Allowed,edge,(strict ht hu).injective.eq_iff,eq_comm (a := k),
    and_comm]

theorem saturated :
    Reports t U h g 1 0 ↔ binding t U h ≤ g := by
  rw [range_iff ht hu]
  have hp := binding_pos ht hu h
  simp only [Allowed,abs_one,le_refl,or_true,zero_lt_one,true_implies,
    not_lt.mpr zero_le_one,false_implies,and_true,true_and,sub_self,zero_mul,edge]
  constructor
  · intro he
    exact (le_max_left _ |g|).trans_eq he
  intro he
  rw [abs_of_pos (hp.trans_le he),max_eq_right he]

theorem saturated_down :
    Reports t U h g (-1) 0 ↔ binding t U h ≤ -g := by
  rw [range_iff ht hu]
  have hp := binding_pos ht hu h
  simp only [Allowed,abs_neg,abs_one,le_refl,or_true,neg_one_lt_zero,true_implies,
    not_lt.mpr (neg_one_lt_zero.le : (-1 : ℝ) ≤ 0),false_implies,and_true,true_and,
    sub_self,zero_mul,edge]
  constructor
  · intro he
    exact (le_max_left _ |g|).trans_eq he
  intro he
  rw [abs_of_neg (by linarith),max_eq_right he]

lemma recover (hm : |M| < 1) (ha : Reports t U h g M m) :
    staggered t U h = m / (1 - |M|) ∧ edge t U h g = binding t U h := by
  obtain ⟨⟨_,hx,_⟩,he⟩ := (range_iff ht hu).mp ha
  exact ⟨(eq_div_iff (by linarith)).mpr (by rw [he,mul_comm]),hx.resolve_right hm.ne⟩

theorem fields (hm : |M| < 1) (hn : M ≠ 0) (ha : Reports t U h g M m)
    (hb : Reports t U k f M m) : h = k ∧ g = f := by
  obtain ⟨hi,hj⟩ := recover ht hu hm ha
  obtain ⟨hk,hl⟩ := recover ht hu hm hb
  have he := (strict ht hu).injective (hi.trans hk.symm)
  subst k
  obtain ⟨_,_,hp,hq⟩ := ((range_iff ht hu).mp ha).1
  obtain ⟨_,_,hr,hs⟩ := ((range_iff ht hu).mp hb).1
  refine ⟨rfl,?_⟩
  rcases hn.lt_or_gt with hh|hh
  · linarith [hq hh,hs hh]
  linarith [hp hh,hr hh]

lemma threshold (h : ℝ) (hm : |M| ≤ 1) : ∃ g, Allowed t U h g M := by
  have hp := binding_pos ht hu h
  rcases le_total 0 M with hh|hh
  · refine ⟨binding t U h,hm,?_,?_,fun h' => (hh.not_gt h').elim⟩ <;>
      simp [edge,abs_of_pos hp]
  refine ⟨-binding t U h,hm,?_,fun h' => (hh.not_gt h').elim,?_⟩ <;>
    simp [edge,abs_of_pos hp]

theorem diamond :
    (∃ h g, Reports t U h g M m) ↔ |M| + |m| < 1 ∨ |M| = 1 ∧ m = 0 := by
  constructor
  · rintro ⟨h,g,ha⟩
    obtain ⟨⟨hb,_⟩,rfl⟩ := (range_iff ht hu).mp ha
    rcases hb.eq_or_lt with he|he
    · exact .inr ⟨he,by simp [he]⟩
    left
    rw [abs_mul,abs_of_pos (by linarith : 0 < 1 - |M|)]
    nlinarith [mul_pos (sub_pos.mpr he) (sub_pos.mpr (interior ht hu h))]
  rintro (hh|⟨hh,rfl⟩)
  · have hd : 0 < 1 - |M| := by linarith [abs_nonneg m]
    have hn : |m / (1 - |M|)| < 1 := by
      rw [abs_div,abs_of_pos hd,div_lt_iff₀ hd]
      linarith
    obtain ⟨h,he,_⟩ := inverse ht hu hn
    obtain ⟨g,hg⟩ := threshold ht hu h (show |M| ≤ 1 by linarith)
    exact ⟨h,g,(range_iff ht hu).mpr ⟨hg,by rw [he,mul_div_cancel₀ _ hd.ne']⟩⟩
  obtain ⟨g,hg⟩ := threshold ht hu 0 hh.le
  exact ⟨0,g,(range_iff ht hu).mpr ⟨hg,by simp [hh]⟩⟩

end

end DFT.Lattice.Bridge.Magnetization
