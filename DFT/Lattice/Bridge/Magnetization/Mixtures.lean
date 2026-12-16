/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Magnetization.Diamond

/-!
# Mixing cannot increase the attainable set of collinear data

For common fields all ground magnetizations have the same weak
sign. The absolute value of the total spin therefore averages
linearly, even at a crossing.

## Main results

* `mixtures` replaces a finite ground ensemble by a pure ground
  vector with the same four spin-resolved charges.
-/

namespace DFT.Lattice.Bridge.Magnetization

noncomputable section
open Real SpinBreaking
open scoped ComplexConjugate

variable {t U h g : ℝ} {s : Sector}

variable {ι : Type*} [Fintype ι] {M m w : ι → ℝ}

omit [Fintype ι] in
lemma common_sign (ht : 0 < t) (hu : 0 < U)
    (ha : ∀ i, Allowed t U h g (M i)) :
    (∀ i, 0 ≤ M i) ∨ ∀ i, M i ≤ 0 := by
  have hp := (binding_pos ht hu h).trans_le (le_max_left _ |g|)
  change 0 < edge t U h g at hp
  rcases le_total 0 g with hh|hh
  · exact .inl fun i => le_of_not_gt fun hf => by linarith [(ha i).2.2.2 hf]
  exact .inr fun i => le_of_not_gt fun hf => by linarith [(ha i).2.2.1 hf]

lemma average_abs (ht : 0 < t) (hu : 0 < U)
    (ha : ∀ i, Allowed t U h g (M i)) (hw : ∀ i, 0 ≤ w i) :
    |∑ i, w i * M i| = ∑ i, w i * |M i| := by
  rcases common_sign ht hu ha with hh|hh
  · rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hh i))]
    simp only [abs_of_nonneg (hh _)]
  rw [abs_of_nonpos (Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw i) (hh i))]
  simp only [abs_of_nonpos (hh _),mul_neg,Finset.sum_neg_distrib]

lemma average_allowed (ht : 0 < t) (hu : 0 < U) (ha : ∀ i, Allowed t U h g (M i))
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) :
    Allowed t U h g (∑ i, w i * M i) := by
  unfold Allowed
  rw [average_abs ht hu ha hw]
  refine ⟨?_,?_,?_,?_⟩
  · exact (Finset.sum_le_sum fun i _ =>
      mul_le_of_le_one_right (hw i) (ha i).1).trans_eq hn
  · by_cases he : edge t U h g = binding t U h
    · exact .inl he
    right
    have hr (i : ι) := (ha i).2.1.resolve_left he
    simp only [hr,mul_one,hn]
  · intro hm
    by_contra he
    refine hm.not_ge (Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw i) ?_)
    exact le_of_not_gt fun hi => he ((ha i).2.2.1 hi)
  intro hm
  by_contra he
  refine hm.not_ge (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) ?_)
  exact le_of_not_gt fun hi => he ((ha i).2.2.2 hi)

theorem mixtures (ht : 0 < t) (hu : 0 < U) (hs : ∀ i, Reports t U h g (M i) (m i))
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) :
    Reports t U h g (∑ i, w i * M i) (∑ i, w i * m i) := by
  have ha (i : ι) := ((range_iff ht hu).mp (hs i)).1
  have he (i : ι) := ((range_iff ht hu).mp (hs i)).2
  refine (range_iff ht hu).mpr ⟨average_allowed ht hu ha hw hn,?_⟩
  rw [average_abs ht hu ha hw]
  simp only [he,← mul_assoc,← Finset.sum_mul,mul_sub,mul_one,Finset.sum_sub_distrib,hn]

end

end DFT.Lattice.Bridge.Magnetization
