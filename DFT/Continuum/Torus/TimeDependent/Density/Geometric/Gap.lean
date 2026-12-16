/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Existence.Uniform

/-!
# A uniform geometric gap at fixed total momentum

For each field mode choose an outgoing configuration that reads off that
mode alone. The total momenta separate these observations.

## Main results

* `Reference.gap` bounds the geometric form below at any nonzero
  trigonometric polynomial of definite total momentum.
* `Reference.nearby` extends the lower bound to an H² neighborhood.
-/

open ForMathlib QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density.Geometric

noncomputable section

variable {N D : ℕ} {ψ : Wf N D}

/-- Exact support of a fixed-momentum trigonometric polynomial. -/
structure Reference (ψ : Wf N D) where
  modes : Finset (Fin N → Mom D)
  populated : modes.Nonempty
  active : ∀ p, p ∈ modes ↔ ψ p ≠ 0
  momentum : Mom D
  fixed : ∀ p ∈ modes, totalMom p = momentum

namespace Reference

def lower (r : Reference ψ) := r.modes.inf' r.populated fun p => ‖ψ p‖ ^ 2

lemma positive (r : Reference ψ) : 0 < r.lower := by
  rw [lower, Finset.lt_inf'_iff]
  exact fun p hp => pow_pos (norm_pos_iff.mpr ((r.active p).mp hp)) _

lemma le (r : Reference ψ) {p : Fin N → Mom D} (hp : p ∈ r.modes) :
    r.lower ≤ ‖ψ p‖ ^ 2 := Finset.inf'_le _ hp

lemma regular (r : Reference ψ) : MemHsN 2 ψ := by
  refine summable_of_ne_finset_zero (s := r.modes) fun p hp => ?_
  simp [not_ne_iff.mp (mt (r.active p).mpr hp)]

/-- Only one transfer contributes at a specified total output momentum. -/
lemma select (r : Reference ψ) (W : Fn D) {p : Fin N → Mom D} {q : Mom D}
    (hp : totalMom p = r.momentum + q) :
    potAct W ψ p = ∑ j, W q * ψ (Function.update p j (p j - q)) := by
  unfold potAct
  refine Finset.sum_congr rfl fun j _ => tsum_eq_single q ?_
  intro k hk
  apply mul_eq_zero_of_right
  by_contra hn
  have he := r.fixed _ ((r.active _).mpr hn)
  have he' : totalMom (Function.update p j (p j - k)) = r.momentum + q - k := by
    unfold totalMom at *
    rw [von_sum_update, hp]
    abel
  rw [he'] at he
  exact hk (add_left_cancel (a := r.momentum) (sub_eq_iff_eq_add.mp he).symm)

variable [NeZero N]

/-- In an outward direction the first coordinate of the output lies beyond
all occupied momenta. Hence only a transfer to particle zero can contribute. -/
lemma witness (r : Reference ψ) (W : Fn D) (q : Mom D) :
    ∃ p, totalMom p = r.momentum + q ∧ r.lower * ‖W q‖ ^ 2 ≤ ‖potAct W ψ p‖ ^ 2 := by
  by_cases hq : q = 0
  · subst q
    obtain ⟨p, hp⟩ := r.populated
    have ht : totalMom p = r.momentum + 0 := by rw [r.fixed p hp, add_zero]
    refine ⟨p, ht, ?_⟩
    rw [r.select W ht]
    simp only [sub_zero, Function.update_eq_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, norm_mul, mul_pow, Complex.norm_natCast]
    have hn : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le (n := N)
    calc
      _ ≤ ‖ψ p‖ ^ 2 * ‖W 0‖ ^ 2 := by gcongr; exact r.le hp
      _ = 1 * (‖W 0‖ ^ 2 * ‖ψ p‖ ^ 2) := by ring
      _ ≤ _ := by gcongr; nlinarith
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hq
  change q i ≠ 0 at hi
  obtain ⟨p, hp, hm⟩ := r.modes.exists_max_image (fun p => p 0 i * q i) r.populated
  let u := Function.update p 0 (p 0 + q)
  have ht : totalMom u = r.momentum + q := by
    rw [← r.fixed p hp]
    unfold totalMom u
    rw [von_sum_update]
    abel
  refine ⟨u, ht, ?_⟩
  rw [r.select W ht, Finset.sum_eq_single (0 : Fin N)]
  · simp only [u, Function.update_self, add_sub_cancel_right,
      Function.update_idem, Function.update_eq_self, norm_mul, mul_pow]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (r.le hp) (sq_nonneg _)
  · intro j _ hj
    apply mul_eq_zero_of_right
    by_contra hn
    have H := hm _ ((r.active _).mpr hn)
    simp only [Function.update_of_ne hj.symm, u, Function.update_self, Pi.add_apply] at H
    nlinarith [sq_pos_of_ne_zero hi]
  · simp

theorem gap (r : Reference ψ) (hD : D ≤ 3) {W : Fn D} (hw : MemL2 W) :
    r.lower * normL2Sq W ≤ normL2SqN (potAct W ψ) := by
  choose p ht h using r.witness W
  have hi : Function.Injective p := by
    intro q k he
    exact add_left_cancel ((ht q).symm.trans ((congrArg totalMom he).trans (ht k)))
  obtain ⟨_, _, B⟩ := nx_potAct_L2 (N := N) hD
  rw [normL2Sq, ← tsum_mul_left]
  exact (hw.mul_left _).tsum_le_tsum_of_inj p hi (fun _ _ => sq_nonneg _) h
    (B W ψ hw r.regular).1

/-- A fixed radius, independent of any Fourier truncation.
The radius here is expressed in the squared Sobolev norm. -/
theorem nearby (r : Reference ψ) (hD : D ≤ 3) :
    ∃ δ > 0, ∀ Φ : Wf N D, MemHsN 2 Φ → normHsSqN 2 (Φ - ψ) ≤ δ →
      ∀ W : Fn D, MemL2 W → r.lower / 4 * normL2Sq W ≤ normL2SqN (potAct W Φ) := by
  obtain ⟨C, hC, B⟩ := nx_potAct_L2 (N := N) hD
  have hg := r.positive
  refine ⟨r.lower / (4 * (C + 1)), by positivity, ?_⟩
  intro Φ hΦ hδ W hw
  have hdiff := ne_memHsN_sub hΦ r.regular
  obtain ⟨hd, he⟩ := B W (Φ - ψ) hw hdiff
  have hh : C * normHsSqN 2 (Φ - ψ) ≤ r.lower / 4 := by
    rw [le_div_iff₀ (by positivity)] at hδ
    linarith [ne_normHsSqN_nonneg 2 (Φ - ψ)]
  have he' : normL2SqN (potAct W (Φ - ψ)) ≤ r.lower / 4 * normL2Sq W := by
    apply he.trans
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hh (nx_normL2Sq_nonneg _)
  have hl := normL2SqN_sub_le (B W Φ hw hΦ).1 hd
  rw [show potAct W Φ - potAct W (Φ - ψ) = potAct W ψ by
    rw [potAct_sub hw hΦ.memL2N r.regular.memL2N, sub_sub_cancel]] at hl
  linarith [r.gap hD hw]

end Reference
end

end DFT.Continuum.Torus.TimeDependent.Density.Geometric
