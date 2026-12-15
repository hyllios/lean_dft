/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import ForMathlib.Analysis.Matrix.DiagonalInverse
import DFT.Lattice.Bridge.BoseMode

/-!
# Extending the Bose function below a positive energy

## Main results

* `fit_iff` shows that the extension leaves the set of exact fits unchanged.
-/

namespace DFT.Lattice.Bridge.BoseLattice

open Matrix Matrix.Spectral QM.ManyBody.BoseMode BoseMode
open scoped ComplexOrder
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T A : Matrix ι ι ℂ}
  {β ε : ℝ} {d : ι → ℝ}

/-- Continue the Bose function affinely below the chosen energy. -/
def extended (β ε x : ℝ) := depletion β (max ε x) + (max ε x - x)

lemma extended_eq {x : ℝ} (h : ε ≤ x) : extended β ε x = depletion β x := by
  simp [extended, max_eq_right h]

lemma continuous_extended (hb : 0 < β) (he : 0 < ε) : Continuous (extended β ε) := by
  have hc : Continuous fun x ↦ Real.exp (β * max ε x) - 1 := by fun_prop
  have ha : Continuous fun x ↦ max ε x - x := by fun_prop
  exact (hc.inv₀ fun x ↦ (depletion_den_pos hb (he.trans_le (le_max_left ε x))).ne').add ha

lemma decreasing (hb : 0 < β) (he : 0 < ε) : StrictAnti (extended β ε) := by
  intro x y h
  rcases le_total ε x with hx | hx
  · rw [extended_eq hx, extended_eq (hx.trans h.le)]
    exact depletion_lt hb (he.trans_le hx) h
  rw [extended, extended, max_eq_left hx]
  rcases lt_or_ge ε y with hy | hy
  · rw [max_eq_right hy.le]
    linarith [depletion_lt hb he hy]
  · rw [max_eq_left hy]
    linarith

lemma extended_pos (hb : 0 < β) (he : 0 < ε) (x : ℝ) : 0 < extended β ε x :=
  add_pos_of_pos_of_nonneg
    (inv_pos.mpr (depletion_den_pos hb (he.trans_le (le_max_left ε x))))
    (sub_nonneg.mpr (le_max_right _ _))

/-- The extra unit gives a strict upper bound even on a single site. -/
def cutoff (β : ℝ) (d : ι → ℝ) := gap β (1 + ∑ i, d i)

omit [DecidableEq ι] in
lemma total_lt (hb : 0 < β) (hd : ∀ i, 0 < d i) :
    0 < cutoff β d ∧ ∑ i, d i < depletion β (cutoff β d) := by
  have ht : 0 < 1 + ∑ i, d i :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ ↦ (hd i).le)
  exact ⟨gap_pos hb ht, ((lt_add_of_pos_left _ zero_lt_one).trans_eq
    ((inverse_depletion hb ht).mpr rfl))⟩

omit [DecidableEq ι] in
lemma interior (hb : 0 < β) (hd : ∀ i, 0 < d i) (i : ι) :
    ∃ a b, extended β (cutoff β d) b < d i ∧ d i < extended β (cutoff β d) a := by
  obtain ⟨he, ht⟩ := total_lt hb hd
  have hi := (Finset.single_le_sum (f := d) (fun j _ ↦ (hd j).le)
    (Finset.mem_univ i)).trans_lt ht
  have hh := half_pos (hd i)
  have heq : d i / 2 = depletion β (gap β (d i / 2)) := (inverse_depletion hb hh).mpr rfl
  have hg : cutoff β d ≤ gap β (d i / 2) := by
    by_contra! h
    linarith [depletion_lt hb (gap_pos hb hh) h, hd i]
  refine ⟨cutoff β d, gap β (d i / 2), ?_, ?_⟩
  · rw [extended_eq hg, ← heq]
    exact half_lt_self (hd i)
  · rwa [extended_eq le_rfl]

lemma mode_le_total (hA : A.IsHermitian) {f : ℝ → ℝ}
    (hp : ∀ i, 0 < f (hA.eigenvalues i)) (h : site (cfc f A) = d) (i : ι) :
    f (hA.eigenvalues i) ≤ ∑ j, d j := by
  have hs : ∑ j, d j = ∑ j, f (hA.eigenvalues j) := by
    rw [← h, ← sum_trace hA, trace, Complex.re_sum]
    rfl
  rw [hs]
  exact Finset.single_le_sum (f := fun j ↦ f (hA.eigenvalues j))
    (fun j _ ↦ (hp j).le) (Finset.mem_univ i)

lemma unchanged (hA : A.IsHermitian) (h : ∀ i, ε ≤ hA.eigenvalues i) :
    cfc (extended β ε) A = cfc (depletion β) A := by
  apply cfc_congr
  rw [hA.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  exact extended_eq (h i)

/-- No mode of a fitted matrix can reach the affine part of the extension. -/
theorem fit_iff (hb : 0 < β) (hd : ∀ i, 0 < d i) (hA : A.IsHermitian) :
    site (cfc (extended β (cutoff β d)) A) = d ↔
      A.PosDef ∧ site (cfc (depletion β) A) = d := by
  obtain ⟨he, ht⟩ := total_lt hb hd
  constructor
  · intro h
    have hl (i : ι) : cutoff β d ≤ hA.eigenvalues i := by
      by_contra! hlt
      have hh := decreasing hb he hlt
      rw [extended_eq le_rfl] at hh
      exact (ht.trans hh).not_ge (mode_le_total hA
        (fun j ↦ extended_pos hb he _) h i)
    rw [unchanged hA hl] at h
    exact ⟨hA.posDef_iff_eigenvalues_pos.mpr fun i ↦ he.trans_le (hl i), h⟩
  · rintro ⟨ha, h⟩
    have hl (i : ι) : cutoff β d ≤ hA.eigenvalues i := by
      by_contra! hlt
      have hp (j : ι) : 0 < depletion β (hA.eigenvalues j) :=
        inv_pos.mpr (depletion_den_pos hb (ha.eigenvalues_pos j))
      exact (ht.trans (depletion_lt hb (ha.eigenvalues_pos i) hlt)).not_ge
        (mode_le_total hA hp h i)
    rwa [unchanged hA hl]

theorem potential (hT : T.IsHermitian) (hb : 0 < β) (hd : ∀ i, 0 < d i) :
    ∃! v, (field T v).PosDef ∧ site (cfc (depletion β) (field T v)) = d := by
  have he := (total_lt hb hd).1
  simp_rw [← fit_iff hb hd (hermitian hT _)]
  exact existsUnique_field hT (continuous_extended hb he) (decreasing hb he) (interior hb hd)

end

end DFT.Lattice.Bridge.BoseLattice
