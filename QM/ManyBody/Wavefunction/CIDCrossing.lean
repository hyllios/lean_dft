/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Wavefunction.TwoDimerCID

/-!
# Exact doubles minimum for two disconnected Hubbard dimers

All doubles outside the three-dimensional reference block have
zero net hopping. Their residual repulsion is nonnegative, with
zero attained by a pair of oppositely polarized fragments.

## Main results

* `full_minimum` computes the global minimum in the complex 37-dimensional space.
* `crossing` locates the change of branch at U = 8t.
-/

noncomputable section

open Finset Matrix Real

namespace QM.ManyBody.TwoDimerCID

def pairMin (t U : ℝ) := U - 2*t - √(4*t^2 + U^2/2)

def doublesMin (t U : ℝ) := min 0 (pairMin t U)

variable {t U : ℝ} (ht : 0 ≤ t) (hu : 0 < U)
include ht hu

lemma separation : 0 < U-pairMin t U := by
  unfold pairMin
  have hp : 0 < √(4*t^2+U^2/2) := by positivity
  linarith

omit ht hu in
lemma squares (t U a b c : ℝ) :
    let e := pairMin t U
    4*(U-e)*(three t U a b c - e*(a^2+b^2+c^2)) =
      (2*(U-e)*b+U*a)^2 + (2*(U-e)*c+U*a)^2 := by
  have he : (U-4*t-pairMin t U)*(U-pairMin t U) = U^2/2 := by
    unfold pairMin
    linarith [sq_sqrt (show 0 ≤ 4*t^2+U^2/2 by positivity)]
  dsimp only [three]
  linear_combination 4*a^2*he

lemma three_lower (a b c : ℝ) :
    pairMin t U*(a^2+b^2+c^2) ≤ three t U a b c := by
  have hp := separation ht hu
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4*(U-pairMin t U) by positivity)
  rw [squares]
  positivity

theorem full_lower {x : Config → ℂ} (hx : Supported CID x) (hn : normSquared x = 1) :
    doublesMin t U ≤ expectation t U x := by
  have hrem : Supported HalfFilled (remainder x) := by
    intro p hp
    simp [remainder,hx p (fun h => hp h.1)]
  have he := (zero_hopping hu).2 _ hrem
  have hnorm : 0 ≤ normSquared (remainder x) :=
    sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hs : 0 ≤ selectedNorm x := by
    unfold selectedNorm
    exact add_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      (Complex.normSq_nonneg _)
  have hc : doublesMin t U ≤ pairMin t U := min_le_right _ _
  have hz : doublesMin t U ≤ 0 := min_le_left _ _
  have hp := mul_le_mul_of_nonneg_right hc hs
  have hh := mul_nonpos_of_nonpos_of_nonneg hz hnorm
  have hsum : doublesMin t U = doublesMin t U * normSquared (remainder x) +
      doublesMin t U * selectedNorm x := by rw [← mul_add,← split_norm,hn,mul_one]
  rw [split_cid hx]
  have hr := three_lower ht hu (x (G,G)).re (x (D,G)).re (x (G,D)).re
  have hi := three_lower ht hu (x (G,G)).im (x (D,G)).im (x (G,D)).im
  simp only [selectedNorm,Complex.normSq_apply] at hp hsum
  linarith

def trialCID (a b : ℝ) (p : Config) : ℂ :=
  if p = (G,G) then a else if p = (D,G) ∨ p = (G,D) then b else 0

omit ht hu in
lemma trial_data (a b t U : ℝ) :
    Supported CID (trialCID a b) ∧ normSquared (trialCID a b) = a^2+b^2+b^2 ∧
    expectation t U (trialCID a b) = three t U a b b := by
  have hx : Supported CID (trialCID a b) := by
    intro p hp
    have hg : p ≠ (G,G) := by rintro rfl; exact hp (by decide)
    have hl : p ≠ (D,G) := by rintro rfl; exact hp (by decide)
    have hr : p ≠ (G,D) := by rintro rfl; exact hp (by decide)
    simp [trialCID,hg,hl,hr]
  have hz : remainder (trialCID a b) = 0 := by
    funext p
    by_cases h : p = (G,G) ∨ p = (D,G) ∨ p = (G,D)
    · simp [remainder,h]
    simp [remainder,trialCID,not_or.mp h]
  refine ⟨hx,?_,?_⟩
  · rw [split_norm,hz]
    simp [selectedNorm,trialCID,G,D,normSquared,Complex.normSq_apply,pow_two]
  · rw [split_cid hx,hz]
    have he : expectation 0 U 0 = 0 := by simp [expectation]
    simp [he,trialCID,G,D,three]

theorem pair_trial :
    ∃ x, Supported CID x ∧ normSquared x = 1 ∧ expectation t U x = pairMin t U := by
  let d := U-pairMin t U
  have hd : 0 < d := separation ht hu
  let n := √(4*d^2+2*U^2)
  have hn : 0 < n := by unfold n; positivity
  have he : n^2 = 4*d^2+2*U^2 := sq_sqrt (by positivity)
  let a := 2*d/n
  let b := -U/n
  have hz : a^2+b^2+b^2 = 1 := by
    dsimp only [a,b]
    field_simp
    linarith
  have hs : 2*d*b+U*a = 0 := by unfold a b; ring
  obtain ⟨hx,hq,hf⟩ := trial_data a b t U
  refine ⟨_,hx,hq.trans hz,?_⟩
  have hw := squares t U a b b
  dsimp only at hw
  rw [hs,hz,mul_one,hf.symm] at hw
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp _).resolve_left (show 4*(U-pairMin t U) ≠ 0 from
    mul_ne_zero (by norm_num) hd.ne')
  simpa using hw

theorem full_minimum :
    ∃ x, Supported CID x ∧ normSquared x = 1 ∧ expectation t U x = doublesMin t U ∧
      ∀ y, Supported CID y → normSquared y = 1 → expectation t U x ≤ expectation t U y := by
  suffices ∃ x, Supported CID x ∧ normSquared x = 1 ∧ expectation t U x = doublesMin t U by
    obtain ⟨x,hx,hn,he⟩ := this
    exact ⟨x,hx,hn,he,fun _ hy hm => he.trans_le (full_lower ht hu hy hm)⟩
  unfold doublesMin
  rcases le_total 0 (pairMin t U) with hp|hp
  · rw [min_eq_left hp]
    exact ⟨fun p => if p = ((3,0),(0,3)) then (1 : ℂ) else 0,parallel_trial t U⟩
  rw [min_eq_right hp]
  exact pair_trial ht hu

theorem crossing :
    (U < 8*t → pairMin t U < 0) ∧ (U = 8*t → pairMin t U = 0) ∧
    (8*t < U → 0 < pairMin t U) := by
  have he := sq_sqrt (show 0 ≤ 4*t^2+U^2/2 by positivity)
  have hp := sqrt_nonneg (4*t^2+U^2/2)
  unfold pairMin
  refine ⟨?_,?_,?_⟩
  · intro h
    nlinarith [mul_pos hu (sub_pos.mpr h)]
  · intro h
    subst U
    nlinarith
  · intro h
    nlinarith [mul_pos hu (sub_pos.mpr h)]

end QM.ManyBody.TwoDimerCID
