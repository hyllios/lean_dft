/-
Copyright (c) 2026 Miguel A. L. Marques, Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques, Stefano Pittalis
-/
import DFT.Lattice.Genericity.Krylov
import DFT.Lattice.HK.SquareWall

/-!
# Ground states and exceptional potentials of the two-fermion square

On the plane of potentials, the two sectors of the hidden involution admit explicit ground
states. Varying the potential along a wall preserves the corresponding ground state on a segment.

## Main results

* `square_segment_plus` and `square_segment_minus` identify these segments.
* `square_plane_exceptional` and `square_exceptional_not_closed` describe the exceptional set.
-/

open DFT.Lattice.HK

open QM.Finite

namespace DFT.Lattice.Genericity

open Matrix

/-- The sum of squares behind `ground_sq_plus`, on plain reals: with `r² = δ² + 4`, `r > 0` and
`σ² ≤ δ²`, the sum of the two weighted squares and the bracket is nonnegative (the sum is the
energy excess of `φ` over the `Q = +1` state, modulo `r² = δ² + 4`). -/
lemma sq_plane_sos {δ σ r f0 f1 f2 f3 f4 f5 : ℝ} (hr0 : 0 < r) (hr : r ^ 2 = δ ^ 2 + 4)
    (hs : σ ^ 2 ≤ δ ^ 2) :
    0 ≤ (r + δ) * (f2 - (r - δ) * (f1 + f4) / 4) ^ 2 +
      (r - δ) * (f3 - (r + δ) * (f1 + f4) / 4) ^ 2 +
      ((r + σ) * f0 ^ 2 + (r - σ) * f5 ^ 2 + r * (f1 - f4) ^ 2 / 2 - 2 * f0 * (f1 - f4) +
        2 * f5 * (f1 - f4)) := by
  have hδlt : δ ^ 2 < r ^ 2 := by linarith
  have hσlt : σ ^ 2 < r ^ 2 := by linarith
  obtain ⟨hδa, hδb⟩ := abs_lt_of_sq_lt_sq' hδlt hr0.le
  obtain ⟨hσa, hσb⟩ := abs_lt_of_sq_lt_sq' hσlt hr0.le
  have hrd1 : 0 < r + δ := by linarith
  have hrd2 : 0 < r - δ := by linarith
  have hrs1 : 0 < r + σ := by linarith
  have hrs2 : 0 < r - σ := by linarith
  have hP0 : 0 ≤ (r + δ) * (f2 - (r - δ) * (f1 + f4) / 4) ^ 2 +
      (r - δ) * (f3 - (r + δ) * (f1 + f4) / 4) ^ 2 := by positivity
  have hAB4 : 0 ≤ (r + σ) * (r - σ) - 4 := by
    have e : (r + σ) * (r - σ) - 4 = δ ^ 2 - σ ^ 2 := by linear_combination hr
    rw [e]; linarith
  have hABM0 : 0 ≤ (r + σ) * (r - σ) *
      ((r + σ) * f0 ^ 2 + (r - σ) * f5 ^ 2 + r * (f1 - f4) ^ 2 / 2 -
      2 * f0 * (f1 - f4) + 2 * f5 * (f1 - f4)) := by
    have e : (r + σ) * (r - σ) * ((r + σ) * f0 ^ 2 + (r - σ) * f5 ^ 2 + r * (f1 - f4) ^ 2 / 2 -
        2 * f0 * (f1 - f4) + 2 * f5 * (f1 - f4)) =
        (r - σ) * ((r + σ) * f0 - (f1 - f4)) ^ 2 + (r + σ) * ((r - σ) * f5 + (f1 - f4)) ^ 2 +
          r * (f1 - f4) ^ 2 * ((r + σ) * (r - σ) - 4) / 2 := by ring
    rw [e]; positivity
  have hM0 : 0 ≤ (r + σ) * f0 ^ 2 + (r - σ) * f5 ^ 2 + r * (f1 - f4) ^ 2 / 2 -
      2 * f0 * (f1 - f4) + 2 * f5 * (f1 - f4) :=
    le_of_mul_le_mul_left (by rw [mul_zero]; exact hABM0) (mul_pos hrs1 hrs2)
  linarith

/-- The `Q = +1` ground state on the plane `v₀ + v₂ = v₁ + v₃`, when `(v₀ − v₃)² ≤ (v₀ − v₁)²`:
`(0, 2, r − δ, r + δ, 2, 0)` with `δ = v₀ − v₁` and `r = √(δ² + 4)` (Penz–van Leeuwen's `Ψ_A`). -/
lemma ground_sq_plus {v : Fin 4 → ℝ} (hv : v 0 + v 2 = v 1 + v 3) {δ r : ℝ} (hδ : v 0 - v 1 = δ)
    (hr0 : 0 < r) (hr : r ^ 2 = δ ^ 2 + 4) (hs : (v 0 - v 3) ^ 2 ≤ δ ^ 2) :
    IsGroundState (hamN H0sq occ4 v) ![0, 2, r - δ, r + δ, 2, 0] := by
  subst hδ
  refine ⟨fun h => by simpa using congrFun h 1, fun φ => ?_⟩
  have h2 : v 2 = v 1 + v 3 - v 0 := by linarith
  have hsos := sq_plane_sos (f0 := φ 0) (f1 := φ 1) (f2 := φ 2) (f3 := φ 3) (f4 := φ 4) (f5 := φ 5)
    hr0 hr hs
  have hN0 : 0 ≤ (2 : ℝ) ^ 2 + (r - (v 0 - v 1)) ^ 2 + (r + (v 0 - v 1)) ^ 2 + 2 ^ 2 := by
    positivity
  have hfin := mul_nonneg hN0 hsos
  rw [qf_sq, qf_sq]
  simp only [Fin.isValue, cons_val_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, add_zero, mul_zero, cons_val_one, sub_self, cons_val, zero_add, sub_zero,
      dotProduct, Fin.sum_univ_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, cons_val_succ,
      cons_val_fin_one, Finset.sum_const_zero, ge_iff_le]
  rw [h2]
  linear_combination hfin -
    (((2 : ℝ) ^ 2 + (r - (v 0 - v 1)) ^ 2 + (r + (v 0 - v 1)) ^ 2 + 2 ^ 2) *
        (-(φ 1 + φ 4) * (r * φ 1 - 4 * φ 2 - 4 * φ 3 + r * φ 4) / 8) -
      2 * r * (φ 0 * φ 0 + φ 1 * φ 1 + φ 2 * φ 2 + φ 3 * φ 3 + φ 4 * φ 4 + φ 5 * φ 5)) * hr

/-- The `Q = −1` ground state on the plane `v₀ + v₂ = v₁ + v₃`, when `(v₀ − v₁)² ≤ (v₀ − v₃)²`:
`(r − σ, 2, 0, 0, −2, −(r + σ))` with `σ = v₀ − v₃` and `r = √(σ² + 4)` (Penz–van Leeuwen's
`Ψ_B`). -/
lemma ground_sq_minus {v : Fin 4 → ℝ} (hv : v 0 + v 2 = v 1 + v 3) {σ r : ℝ} (hσ : v 0 - v 3 = σ)
    (hr0 : 0 < r) (hr : r ^ 2 = σ ^ 2 + 4) (hs : (v 0 - v 1) ^ 2 ≤ σ ^ 2) :
    IsGroundState (hamN H0sq occ4 v) ![r - σ, 2, 0, 0, -2, -(r + σ)] := by
  subst hσ
  refine ⟨fun h => by simpa using congrFun h 1, fun φ => ?_⟩
  have h2 : v 2 = v 1 + v 3 - v 0 := by linarith
  have hsos := sq_plane_sos (f0 := φ 2) (f1 := φ 1) (f2 := φ 0) (f3 := -φ 5) (f4 := -φ 4)
    (f5 := -φ 3) hr0 hr hs
  have hN0 : 0 ≤ (r - (v 0 - v 3)) ^ 2 + 2 ^ 2 + 2 ^ 2 + (r + (v 0 - v 3)) ^ 2 := by positivity
  have hfin := mul_nonneg hN0 hsos
  rw [qf_sq, qf_sq]
  simp only [Fin.isValue, neg_add_rev, neg_sub, cons_val_zero, cons_val_one, cons_val, mul_neg,
      mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      add_zero, neg_zero, even_two, Even.neg_pow, neg_mul, sub_neg_eq_add, dotProduct,
      Fin.sum_univ_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, cons_val_succ, neg_neg,
      cons_val_fin_one, Finset.sum_const, Finset.card_singleton, one_smul, zero_add, ge_iff_le]
  rw [h2]
  linear_combination hfin -
    (((r - (v 0 - v 3)) ^ 2 + 2 ^ 2 + 2 ^ 2 + (r + (v 0 - v 3)) ^ 2) *
        (-(φ 1 - φ 4) * (-4 * φ 0 + r * φ 1 - r * φ 4 + 4 * φ 5) / 8) -
      2 * r * (φ 0 * φ 0 + φ 1 * φ 1 + φ 2 * φ 2 + φ 3 * φ 3 + φ 4 * φ 4 + φ 5 * φ 5)) * hr

/-- On the plane `v₀ + v₂ = v₁ + v₃`, at a non-constant potential, some ground state is also a
ground state of a potential that differs by more than a constant; no gap is assumed (compare
`square_wall`). The witness is the explicit ground state of `ground_sq_plus` or `ground_sq_minus`,
moved along `(1, 1, −1, −1)` or `(1, −1, −1, 1)`. -/
theorem square_plane_shared {v : Fin 4 → ℝ} (hv : v 0 + v 2 = v 1 + v 3)
    (hnc : ¬ ∃ k : ℝ, ∀ i, v i = k) :
    ∃ ψ : Fin 6 → ℝ, ∃ v' : Fin 4 → ℝ, IsGroundState (hamN H0sq occ4 v) ψ ∧
      IsGroundState (hamN H0sq occ4 v') ψ ∧ ¬ ∃ k : ℝ, ∀ i, v i - v' i = k := by
  have hconst : ∀ k : ℝ, v 0 = k → v 1 = k → v 3 = k → False := by
    intro k h0 h1 h3
    apply hnc
    refine ⟨k, fun i => ?_⟩
    fin_cases i <;> simp <;> linarith
  rcases le_total ((v 0 - v 3) ^ 2) ((v 0 - v 1) ^ 2) with hs | hs
  · -- the `Q = +1` sector: move along `w = (1, 1, −1, −1)`, which keeps `δ` and shifts `σ` by `2ε`
    have hr0 : 0 < Real.sqrt ((v 0 - v 1) ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
    have hr : Real.sqrt ((v 0 - v 1) ^ 2 + 4) ^ 2 = (v 0 - v 1) ^ 2 + 4 :=
      Real.sq_sqrt (by positivity)
    obtain ⟨ε, hε0, hεs⟩ : ∃ ε : ℝ, ε ≠ 0 ∧ (v 0 - v 3 + 2 * ε) ^ 2 ≤ (v 0 - v 1) ^ 2 := by
      by_cases hσ : v 0 - v 3 = 0
      · refine ⟨(v 0 - v 1) / 2, fun h => hconst (v 0) rfl (by linarith) (by linarith), ?_⟩
        rw [hσ]; nlinarith
      · exact ⟨-(v 0 - v 3), neg_ne_zero.mpr hσ, by nlinarith⟩
    refine ⟨_, v + ε • ![1, 1, -1, -1], ground_sq_plus hv rfl hr0 hr hs, ?_, ?_⟩
    · refine ground_sq_plus ?_ ?_ hr0 hr ?_
      · simp; linarith
      · simp
      · simp; nlinarith
    · rintro ⟨k, hk⟩
      have h0 := hk 0
      have h2 := hk 2
      simp at h0 h2
      exact hε0 (by linarith)
  · -- the `Q = −1` sector: move along `w = (1, −1, −1, 1)`, which keeps `σ` and shifts `δ` by `2ε`
    have hr0 : 0 < Real.sqrt ((v 0 - v 3) ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
    have hr : Real.sqrt ((v 0 - v 3) ^ 2 + 4) ^ 2 = (v 0 - v 3) ^ 2 + 4 :=
      Real.sq_sqrt (by positivity)
    obtain ⟨ε, hε0, hεs⟩ : ∃ ε : ℝ, ε ≠ 0 ∧ (v 0 - v 1 + 2 * ε) ^ 2 ≤ (v 0 - v 3) ^ 2 := by
      by_cases hδ : v 0 - v 1 = 0
      · refine ⟨(v 0 - v 3) / 2, fun h => hconst (v 0) rfl (by linarith) (by linarith), ?_⟩
        rw [hδ]; nlinarith
      · exact ⟨-(v 0 - v 1), neg_ne_zero.mpr hδ, by nlinarith⟩
    refine ⟨_, v + ε • ![1, -1, -1, 1], ground_sq_minus hv rfl hr0 hr hs, ?_, ?_⟩
    · refine ground_sq_minus ?_ ?_ hr0 hr ?_
      · simp; linarith
      · simp
      · simp; nlinarith
    · rintro ⟨k, hk⟩
      have h0 := hk 0
      have h2 := hk 2
      simp at h0 h2
      exact hε0 (by linarith)

/-! ### The exact segment along a fixed direction -/

/-- On the plane `v₀ + v₂ = v₁ + v₃` the `Q = +1` state `(0, 2, r − δ, r + δ, 2, 0)`, `δ = v₀ − v₁`,
`r² = δ² + 4`, is an eigenvector with eigenvalue `v₁ + v₃ + 4 − r`, whatever `σ = v₀ − v₃`; it is a
ground state only when `σ² ≤ δ²` (`ground_sq_plus`, `square_segment_plus`). -/
lemma eigen_sq_plus {v : Fin 4 → ℝ} (hv : v 0 + v 2 = v 1 + v 3) {δ r : ℝ} (hδ : v 0 - v 1 = δ)
    (hr : r ^ 2 = δ ^ 2 + 4) :
    hamN H0sq occ4 v *ᵥ ![0, 2, r - δ, r + δ, 2, 0] =
      (v 1 + v 3 + 4 - r) • ![0, 2, r - δ, r + δ, 2, 0] := by
  subst hδ
  have h2 : v 2 = v 1 + v 3 - v 0 := by linarith
  ext i
  rw [hamN_mulVec_apply]
  fin_cases i <;>
    simp [H0sq, occ4, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, h2] <;>
    linarith [hr]

/-- The exact segment along `(1, 1, −1, −1)`: on the plane `v₀ + v₂ = v₁ + v₃`, the `Q = +1` state
`(0, 2, r − δ, r + δ, 2, 0)` of `v` (`δ = v₀ − v₁`, `r² = δ² + 4`) is a ground state of
`v + ε (1, 1, −1, −1)` if and only if `(v₀ − v₃ + 2ε)² ≤ δ²`. The direction keeps `δ` and the plane
and shifts `σ = v₀ − v₃` by `2ε`; beyond the segment the `Q = −1` state of the moved potential
`v + ε (1, 1, −1, −1)` is a test vector with a strictly lower Rayleigh quotient. -/
theorem square_segment_plus {v : Fin 4 → ℝ} (hv : v 0 + v 2 = v 1 + v 3) {δ r : ℝ}
    (hδ : v 0 - v 1 = δ) (hr0 : 0 < r) (hr : r ^ 2 = δ ^ 2 + 4) (ε : ℝ) :
    IsGroundState (hamN H0sq occ4 (v + ε • ![1, 1, -1, -1])) ![0, 2, r - δ, r + δ, 2, 0] ↔
      (v 0 - v 3 + 2 * ε) ^ 2 ≤ δ ^ 2 := by
  constructor
  · intro hψ
    by_contra hlt
    rw [not_le] at hlt
    subst hδ
    have hs0 : 0 < Real.sqrt ((v 0 - v 3 + 2 * ε) ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
    have hs : Real.sqrt ((v 0 - v 3 + 2 * ε) ^ 2 + 4) ^ 2 = (v 0 - v 3 + 2 * ε) ^ 2 + 4 :=
      Real.sq_sqrt (by positivity)
    set s := Real.sqrt ((v 0 - v 3 + 2 * ε) ^ 2 + 4)
    have hrs : r < s := by nlinarith
    have h2 : v 2 = v 1 + v 3 - v 0 := by linarith
    have hid : qf (hamN H0sq occ4 (v + ε • ![1, 1, -1, -1]))
          ![s - (v 0 - v 3 + 2 * ε), 2, 0, 0, -2, -(s + (v 0 - v 3 + 2 * ε))] *
          (![0, 2, r - (v 0 - v 1), r + (v 0 - v 1), 2, 0] ⬝ᵥ
            ![0, 2, r - (v 0 - v 1), r + (v 0 - v 1), 2, 0]) -
        qf (hamN H0sq occ4 (v + ε • ![1, 1, -1, -1]))
            ![0, 2, r - (v 0 - v 1), r + (v 0 - v 1), 2, 0] *
          (![s - (v 0 - v 3 + 2 * ε), 2, 0, 0, -2, -(s + (v 0 - v 3 + 2 * ε))] ⬝ᵥ
            ![s - (v 0 - v 3 + 2 * ε), 2, 0, 0, -2, -(s + (v 0 - v 3 + 2 * ε))]) =
        16 * r ^ 2 * s ^ 2 * (r - s) := by
      rw [qf_sq, qf_sq]
      simp [dotProduct, Fin.sum_univ_succ]
      linear_combination
        (-32*ε^2*s - 24*ε*s*v 0 - 8*ε*s*v 1 + 8*ε*s*v 2 + 24*ε*s*v 3 - 16*r*s^2 + 16*s^3 -
          4*s*v 0^2 - 4*s*v 0*v 1 + 4*s*v 0*v 2 + 8*s*v 0*v 3 + 4*s*v 1*v 3 - 4*s*v 2*v 3 -
          4*s*v 3^2 - 32*s) * hr +
        (-12*r*v 0^2 + 24*r*v 0*v 1 - 4*r*v 0*v 2 + 4*r*v 0*v 3 - 12*r*v 1^2 + 4*r*v 1*v 2 -
          4*r*v 1*v 3 - 32*r + 16*s*v 0^2 - 32*s*v 0*v 1 + 16*s*v 1^2 + 64*s) * hs +
        (-32*ε^2*r*v 0 + 32*ε^2*r*v 1 - 32*ε*r*v 0^2 + 32*ε*r*v 0*v 1 + 32*ε*r*v 0*v 3 -
          32*ε*r*v 1*v 3 + 16*ε*s*v 0^2 - 32*ε*s*v 0*v 1 + 16*ε*s*v 1^2 + 64*ε*s - 8*r*v 0^3 +
          8*r*v 0^2*v 1 + 16*r*v 0^2*v 3 - 16*r*v 0*v 1*v 3 - 8*r*v 0*v 3^2 - 32*r*v 0 +
          8*r*v 1*v 3^2 + 32*r*v 1 + 8*s*v 0^3 - 16*s*v 0^2*v 1 - 8*s*v 0^2*v 3 +
          8*s*v 0*v 1^2 + 16*s*v 0*v 1*v 3 + 32*s*v 0 - 8*s*v 1^2*v 3 - 32*s*v 3) * h2
    have key := hψ.2 ![s - (v 0 - v 3 + 2 * ε), 2, 0, 0, -2, -(s + (v 0 - v 3 + 2 * ε))]
    have hpos : 0 < 16 * r ^ 2 * s ^ 2 * (s - r) := by
      have := sub_pos.mpr hrs
      positivity
    linarith
  · intro hs
    refine ground_sq_plus ?_ ?_ hr0 hr ?_
    · simp; linarith
    · simp; linarith
    · simp; nlinarith

/-- The exact segment along `(1, −1, −1, 1)`: on the plane `v₀ + v₂ = v₁ + v₃`, the `Q = −1` state
`(r − σ, 2, 0, 0, −2, −(r + σ))` of `v` (`σ = v₀ − v₃`, `r² = σ² + 4`) is a ground state of
`v + ε (1, −1, −1, 1)` if and only if `(v₀ − v₁ + 2ε)² ≤ σ²` (the mirror of
`square_segment_plus`). -/
theorem square_segment_minus {v : Fin 4 → ℝ} (hv : v 0 + v 2 = v 1 + v 3) {σ r : ℝ}
    (hσ : v 0 - v 3 = σ) (hr0 : 0 < r) (hr : r ^ 2 = σ ^ 2 + 4) (ε : ℝ) :
    IsGroundState (hamN H0sq occ4 (v + ε • ![1, -1, -1, 1])) ![r - σ, 2, 0, 0, -2, -(r + σ)] ↔
      (v 0 - v 1 + 2 * ε) ^ 2 ≤ σ ^ 2 := by
  constructor
  · intro hψ
    by_contra hlt
    rw [not_le] at hlt
    subst hσ
    have hs0 : 0 < Real.sqrt ((v 0 - v 1 + 2 * ε) ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
    have hs : Real.sqrt ((v 0 - v 1 + 2 * ε) ^ 2 + 4) ^ 2 = (v 0 - v 1 + 2 * ε) ^ 2 + 4 :=
      Real.sq_sqrt (by positivity)
    set s := Real.sqrt ((v 0 - v 1 + 2 * ε) ^ 2 + 4)
    have hrs : r < s := by nlinarith
    have h2 : v 2 = v 1 + v 3 - v 0 := by linarith
    have hid : qf (hamN H0sq occ4 (v + ε • ![1, -1, -1, 1]))
          ![0, 2, s - (v 0 - v 1 + 2 * ε), s + (v 0 - v 1 + 2 * ε), 2, 0] *
          (![r - (v 0 - v 3), 2, 0, 0, -2, -(r + (v 0 - v 3))] ⬝ᵥ
            ![r - (v 0 - v 3), 2, 0, 0, -2, -(r + (v 0 - v 3))]) -
        qf (hamN H0sq occ4 (v + ε • ![1, -1, -1, 1]))
            ![r - (v 0 - v 3), 2, 0, 0, -2, -(r + (v 0 - v 3))] *
          (![0, 2, s - (v 0 - v 1 + 2 * ε), s + (v 0 - v 1 + 2 * ε), 2, 0] ⬝ᵥ
            ![0, 2, s - (v 0 - v 1 + 2 * ε), s + (v 0 - v 1 + 2 * ε), 2, 0]) =
        16 * r ^ 2 * s ^ 2 * (r - s) := by
      rw [qf_sq, qf_sq]
      simp [dotProduct, Fin.sum_univ_succ]
      linear_combination
        (-32*ε^2*s - 24*ε*s*v 0 + 24*ε*s*v 1 + 8*ε*s*v 2 - 8*ε*s*v 3 - 16*r*s^2 + 16*s^3 -
          4*s*v 0^2 + 8*s*v 0*v 1 + 4*s*v 0*v 2 - 4*s*v 0*v 3 - 4*s*v 1^2 - 4*s*v 1*v 2 +
          4*s*v 1*v 3 - 32*s) * hr +
        (-12*r*v 0^2 + 4*r*v 0*v 1 - 4*r*v 0*v 2 + 24*r*v 0*v 3 - 4*r*v 1*v 3 + 4*r*v 2*v 3 -
          12*r*v 3^2 - 32*r + 16*s*v 0^2 - 32*s*v 0*v 3 + 16*s*v 3^2 + 64*s) * hs +
        (-32*ε^2*r*v 0 + 32*ε^2*r*v 3 - 32*ε*r*v 0^2 + 32*ε*r*v 0*v 1 + 32*ε*r*v 0*v 3 -
          32*ε*r*v 1*v 3 + 16*ε*s*v 0^2 - 32*ε*s*v 0*v 3 + 16*ε*s*v 3^2 + 64*ε*s - 8*r*v 0^3 +
          16*r*v 0^2*v 1 + 8*r*v 0^2*v 3 - 8*r*v 0*v 1^2 - 16*r*v 0*v 1*v 3 - 32*r*v 0 +
          8*r*v 1^2*v 3 + 32*r*v 3 + 8*s*v 0^3 - 8*s*v 0^2*v 1 - 16*s*v 0^2*v 3 +
          16*s*v 0*v 1*v 3 + 8*s*v 0*v 3^2 + 32*s*v 0 - 8*s*v 1*v 3^2 - 32*s*v 1) * h2
    have key := hψ.2 ![0, 2, s - (v 0 - v 1 + 2 * ε), s + (v 0 - v 1 + 2 * ε), 2, 0]
    have hpos : 0 < 16 * r ^ 2 * s ^ 2 * (s - r) := by
      have := sub_pos.mpr hrs
      positivity
    linarith
  · intro hs
    refine ground_sq_minus ?_ ?_ hr0 hr ?_
    · simp; linarith
    · simp; linarith
    · simp; nlinarith

/-- The square counterexample `v = (3/4, −3/4, −3/4, 3/4)`, `Ψ_A ∝ (0, 2, 1, 4, 2, 0)`: `Ψ_A` is a
ground state of `v + ε (1, 1, −1, −1)` exactly for `|ε| ≤ 3/4`, three times the bound `g/2 = 1/4`
of `square_wall_plus` (here `σ = 0`, so its direction is `(1, 1, −1, −1)`; gap `g = 1/2`:
`square_gap₀`, `square_gap₀_sharp`). Beyond the segment `Ψ_A` is still an eigenvector
(`eigen_sq_plus`), not a ground state. -/
theorem square_example_segment (ε : ℝ) :
    IsGroundState (hamN H0sq occ4 (![3/4, -3/4, -3/4, 3/4] + ε • ![1, 1, -1, -1]))
      ![0, 2, 1, 4, 2, 0] ↔ |ε| ≤ 3/4 := by
  have h := square_segment_plus (v := ![3/4, -3/4, -3/4, 3/4]) (δ := 3/2) (r := 5/2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ε
  have hvec : (![0, 2, 5/2 - 3/2, 5/2 + 3/2, 2, 0] : Fin 6 → ℝ) = ![0, 2, 1, 4, 2, 0] := by
    norm_num
  rw [hvec] at h
  rw [h, abs_le]
  simp only [Fin.isValue, cons_val_zero, cons_val, sub_self, zero_add]
  constructor
  · intro h1; constructor <;> nlinarith
  · rintro ⟨h1, h2⟩; nlinarith

section shared
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V]

/-- If `ψ` is a ground state of `H(v)` and of `H(v')`, then `Σᵢ (vᵢ − v'ᵢ) nᵢ(c)` takes one value on
the support of `ψ` (the argument inside `strong_hk`). -/
lemma support_const_of_shared {H0 : Matrix C C ℝ} (hH0 : H0.IsSymm) {n : V → C → ℝ}
    {v v' : V → ℝ} {ψ : C → ℝ} (hψ : IsGroundState (hamN H0 n v) ψ)
    (hψ' : IsGroundState (hamN H0 n v') ψ) :
    ∃ κ : ℝ, ∀ c, ψ c ≠ 0 → ∑ i, (v i - v' i) * n i c = κ := by
  have e1 := isGroundState_eigen (hamN_isSymm hH0 n v) hψ
  have e2 := isGroundState_eigen (hamN_isSymm hH0 n v') hψ'
  refine ⟨qf (hamN H0 n v) ψ / (ψ ⬝ᵥ ψ) - qf (hamN H0 n v') ψ / (ψ ⬝ᵥ ψ), fun c hc => ?_⟩
  have h1 := congrFun e1 c
  have h2 := congrFun e2 c
  rw [hamN_mulVec_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
  have hs : ∑ i, (v i - v' i) * n i c = ∑ i, v i * n i c - ∑ i, v' i * n i c := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  apply mul_right_cancel₀ hc
  rw [hs]
  linear_combination h1 - h2

end shared

/-- A ground state of two fermions on the square at a constant potential is a ground state of
`H(v')` only if `v'` is constant (for every state of the twofold-degenerate ground level). -/
theorem square_const_shared (k : ℝ) {ψ : Fin 6 → ℝ} {v' : Fin 4 → ℝ}
    (hψ : IsGroundState (hamN H0sq occ4 fun _ => k) ψ)
    (hψ' : IsGroundState (hamN H0sq occ4 v') ψ) : ∃ c : ℝ, ∀ i, k - v' i = c := by
  -- the ground space of the uniform square: four squares vanish
  have hp := hψ.2 ![0, 1, 1, 1, 1, 0]
  rw [qf_sq, qf_sq] at hp
  simp only [Fin.isValue, dotProduct, Fin.sum_univ_succ, cons_val_zero, mul_zero, cons_val_succ,
      mul_one, Finset.univ_unique, Fin.default_eq_zero, cons_val_fin_one, Finset.sum_const_zero,
      add_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      cons_val_one, sub_self, cons_val, one_pow, one_mul, sub_zero, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fin.reduceSucc, Finset.sum_singleton] at hp
  have hS : 2 * (ψ 2 - (ψ 1 + ψ 4) / 2) ^ 2 + 2 * (ψ 3 - (ψ 1 + ψ 4) / 2) ^ 2 +
      2 * (ψ 0 - (ψ 1 - ψ 4) / 2) ^ 2 + 2 * (ψ 5 + (ψ 1 - ψ 4) / 2) ^ 2 ≤ 0 := by
    linear_combination hp / 4
  have z1 : (ψ 2 - (ψ 1 + ψ 4) / 2) ^ 2 = 0 := by
    nlinarith [sq_nonneg (ψ 2 - (ψ 1 + ψ 4) / 2), sq_nonneg (ψ 3 - (ψ 1 + ψ 4) / 2),
      sq_nonneg (ψ 0 - (ψ 1 - ψ 4) / 2), sq_nonneg (ψ 5 + (ψ 1 - ψ 4) / 2)]
  have z2 : (ψ 3 - (ψ 1 + ψ 4) / 2) ^ 2 = 0 := by
    nlinarith [sq_nonneg (ψ 2 - (ψ 1 + ψ 4) / 2), sq_nonneg (ψ 3 - (ψ 1 + ψ 4) / 2),
      sq_nonneg (ψ 0 - (ψ 1 - ψ 4) / 2), sq_nonneg (ψ 5 + (ψ 1 - ψ 4) / 2)]
  have z3 : (ψ 0 - (ψ 1 - ψ 4) / 2) ^ 2 = 0 := by
    nlinarith [sq_nonneg (ψ 2 - (ψ 1 + ψ 4) / 2), sq_nonneg (ψ 3 - (ψ 1 + ψ 4) / 2),
      sq_nonneg (ψ 0 - (ψ 1 - ψ 4) / 2), sq_nonneg (ψ 5 + (ψ 1 - ψ 4) / 2)]
  have z4 : (ψ 5 + (ψ 1 - ψ 4) / 2) ^ 2 = 0 := by
    nlinarith [sq_nonneg (ψ 2 - (ψ 1 + ψ 4) / 2), sq_nonneg (ψ 3 - (ψ 1 + ψ 4) / 2),
      sq_nonneg (ψ 0 - (ψ 1 - ψ 4) / 2), sq_nonneg (ψ 5 + (ψ 1 - ψ 4) / 2)]
  have e1 : ψ 1 = ψ 2 + ψ 0 := by
    have := pow_eq_zero_iff two_ne_zero |>.mp z1
    have := pow_eq_zero_iff two_ne_zero |>.mp z3
    linarith
  have e4 : ψ 4 = ψ 2 - ψ 0 := by
    have := pow_eq_zero_iff two_ne_zero |>.mp z1
    have := pow_eq_zero_iff two_ne_zero |>.mp z3
    linarith
  have e3 : ψ 3 = ψ 2 := by
    have := pow_eq_zero_iff two_ne_zero |>.mp z1
    have := pow_eq_zero_iff two_ne_zero |>.mp z2
    linarith
  have e5 : ψ 5 = -ψ 0 := by
    have := pow_eq_zero_iff two_ne_zero |>.mp z3
    have := pow_eq_zero_iff two_ne_zero |>.mp z4
    linarith
  clear hp hS z1 z2 z3 z4
  -- the potential difference is constant on the support
  obtain ⟨κ, hκ⟩ := support_const_of_shared H0sq_isSymm hψ hψ'
  have hκ' : ∀ c, ψ c ≠ 0 → ∑ i, (k - v' i) * occ4 i c = κ := hκ
  have s0 := hκ' 0
  have s1 := hκ' 1
  have s2 := hκ' 2
  have s3 := hκ' 3
  have s4 := hκ' 4
  have s5 := hκ' 5
  simp only [Fin.isValue, ne_eq, occ4, cons_val', cons_val_zero, cons_val_fin_one,
      Fin.sum_univ_succ, mul_one, cons_val_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      mul_zero, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_const_zero, add_zero,
      cons_val_one, zero_add, cons_val, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_singleton, one_smul, Finset.sum_singleton, Fin.reduceSucc] at s0 s1 s2 s3 s4 s5
  by_cases ha : ψ 2 = 0 <;> by_cases hb : ψ 0 = 0
  · exfalso
    apply hψ.1
    funext i
    fin_cases i <;> simp <;> linarith
  · -- ψ = ψ₀ (1, 1, 0, 0, −1, −1): v' = (p, q, q, p), then p = q
    have t0 := s0 hb
    have t1 := s1 (by rw [e1, ha]; simpa using hb)
    have t4 := s4 (by rw [e4, ha]; simpa using hb)
    have t5 := s5 (by rw [e5]; simpa using hb)
    have h12 : v' 2 = v' 1 := by linarith
    have h30 : v' 3 = v' 0 := by linarith
    have ht := hψ'.2 ![0, 2, 2 - (v' 0 - v' 1), 2 + (v' 0 - v' 1), 2, 0]
    rw [qf_sq, qf_sq] at ht
    simp only [Fin.isValue, dotProduct, Fin.sum_univ_succ, cons_val_zero, mul_zero, cons_val_succ,
        Finset.univ_unique, Fin.default_eq_zero, cons_val_fin_one, Finset.sum_const_zero, add_zero,
        zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, cons_val_one,
        sub_self, cons_val, sub_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc,
        Finset.sum_singleton] at ht
    rw [e1, e3, e4, e5, ha, h12, h30] at ht
    have hb2 : 0 < ψ 0 ^ 2 := by positivity
    have h16 : ψ 0 ^ 2 * (16 * (v' 0 - v' 1) ^ 2) ≤ 0 := by linear_combination ht
    have hpq : (v' 0 - v' 1) ^ 2 = 0 := by
      by_contra hne
      have hpos : 0 < 16 * (v' 0 - v' 1) ^ 2 :=
        mul_pos (by norm_num) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne))
      have := mul_pos hb2 hpos
      linarith
    have h01 : v' 0 = v' 1 := by
      have := pow_eq_zero_iff two_ne_zero |>.mp hpq; linarith
    exact ⟨k - v' 0, fun i => by fin_cases i <;> simp <;> linarith⟩
  · -- ψ = ψ₂ (0, 1, 1, 1, 1, 0): v' = (p, p, q, q), then p = q
    have t1 := s1 (by rw [e1, hb]; simpa using ha)
    have t2 := s2 ha
    have t3 := s3 (by rw [e3]; exact ha)
    have t4 := s4 (by rw [e4, hb]; simpa using ha)
    have h10 : v' 1 = v' 0 := by linarith
    have h32 : v' 3 = v' 2 := by linarith
    have ht := hψ'.2 ![2 - (v' 0 - v' 2), 2, 0, 0, -2, -(2 + (v' 0 - v' 2))]
    rw [qf_sq, qf_sq] at ht
    simp only [Fin.isValue, dotProduct, neg_add_rev, neg_sub, Fin.sum_univ_succ, cons_val_zero,
        cons_val_succ, mul_zero, mul_neg, neg_mul, neg_neg, Finset.univ_unique,
        Fin.default_eq_zero, cons_val_fin_one, Finset.sum_const, Finset.card_singleton, one_smul,
        zero_add, cons_val_one, cons_val, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_mul, add_zero, neg_zero, even_two, Even.neg_pow, sub_neg_eq_add,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc, Finset.sum_singleton] at ht
    rw [e1, e3, e4, e5, hb, h10, h32] at ht
    have ha2 : 0 < ψ 2 ^ 2 := by positivity
    have h16 : ψ 2 ^ 2 * (16 * (v' 0 - v' 2) ^ 2) ≤ 0 := by linear_combination ht
    have hpq : (v' 0 - v' 2) ^ 2 = 0 := by
      by_contra hne
      have hpos : 0 < 16 * (v' 0 - v' 2) ^ 2 :=
        mul_pos (by norm_num) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne))
      have := mul_pos ha2 hpos
      linarith
    have h02 : v' 0 = v' 2 := by
      have := pow_eq_zero_iff two_ne_zero |>.mp hpq; linarith
    exact ⟨k - v' 0, fun i => by fin_cases i <;> simp <;> linarith⟩
  · -- both amplitudes nonzero: at least five configurations, all couplings equal
    have t0 := s0 hb
    have t2 := s2 ha
    have t3 := s3 (by rw [e3]; exact ha)
    have t5 := s5 (by rw [e5]; simpa using hb)
    by_cases hab : ψ 2 + ψ 0 = 0
    · have t4 := s4 (by rw [e4]; intro h; exact ha (by linarith))
      exact ⟨k - v' 0, fun i => by fin_cases i <;> simp <;> linarith only [t0, t2, t3, t5, t4]⟩
    · have t1 := s1 (by rw [e1]; exact hab)
      exact ⟨k - v' 0, fun i => by fin_cases i <;> simp <;> linarith only [t0, t2, t3, t5, t1]⟩

/-- **The direction of the wall.** On the plane `v₀ + v₂ = v₁ + v₃`, at a gapped ground state, if
`(v₀ − v₃)² ≤ (v₀ − v₁)²` (paper: `|v₁ − v₄| ≤ |v₁ − v₂|`) the ground state is shared along
`w = (1, 1, −1, −1)`: by the gap it is a multiple of the explicit state of `ground_sq_plus`, which
vanishes on the configurations `01` and `23`. -/
theorem square_wall_plus {v : Fin 4 → ℝ} (hv : v 0 + v 2 = v 1 + v 3) {ψ : Fin 6 → ℝ}
    (hψ : IsGroundState (hamN H0sq occ4 v) ψ) (hN : ψ ⬝ᵥ ψ = 1) {g : ℝ} (hg : 0 < g)
    (hgap : ∀ χ, ψ ⬝ᵥ χ = 0 → (qf (hamN H0sq occ4 v) ψ + g) * (χ ⬝ᵥ χ) ≤ qf (hamN H0sq occ4 v) χ)
    (hs : (v 0 - v 3) ^ 2 ≤ (v 0 - v 1) ^ 2) :
    ∀ ε : ℝ, |ε| * 2 ≤ g → IsGroundState (hamN H0sq occ4 (v + ε • ![1, 1, -1, -1])) ψ := by
  have hS : (hamN H0sq occ4 v).IsSymm := hamN_isSymm H0sq_isSymm occ4 v
  set r := Real.sqrt ((v 0 - v 1) ^ 2 + 4)
  have hp := ground_sq_plus hv rfl (Real.sqrt_pos.2 (by positivity))
    (Real.sq_sqrt (by positivity)) hs
  have hu := unique_of_gap hS hψ hN hg hgap hp
  set a := ψ ⬝ᵥ ![0, 2, r - (v 0 - v 1), r + (v 0 - v 1), 2, 0]
  have h1 := congrFun hu 1
  have h0 := congrFun hu 0
  have h5 := congrFun hu 5
  simp only [Pi.smul_apply, smul_eq_mul, Fin.isValue, cons_val_one, cons_val_zero] at h0 h1
  have ha : a ≠ 0 := by
    intro ha; rw [ha, zero_mul] at h1; norm_num at h1
  have z0 : ψ 0 = 0 := by
    rcases mul_eq_zero.1 h0.symm with h | h
    · exact absurd h ha
    · exact h
  have z5 : ψ 5 = 0 := by
    have h5' : (0 : ℝ) = a * ψ 5 := by simpa using h5
    rcases mul_eq_zero.1 h5'.symm with h | h
    · exact absurd h ha
    · exact h
  intro ε hε
  refine persist_of_gap H0sq_isSymm hψ hN hgap (κ := 0) (m := 2) ?_ ?_ hε
  · intro c hc; fin_cases c
    · exact absurd z0 hc
    all_goals first | exact absurd z5 hc | simp [occ4, Fin.sum_univ_succ]
  · intro c; fin_cases c <;> norm_num [occ4, Fin.sum_univ_succ]

/-- The other case: if `(v₀ − v₁)² ≤ (v₀ − v₃)²` the gapped ground state is shared along
`w = (1, −1, −1, 1)` (a multiple of the state of `ground_sq_minus`, vanishing on `03` and `12`). -/
theorem square_wall_minus {v : Fin 4 → ℝ} (hv : v 0 + v 2 = v 1 + v 3) {ψ : Fin 6 → ℝ}
    (hψ : IsGroundState (hamN H0sq occ4 v) ψ) (hN : ψ ⬝ᵥ ψ = 1) {g : ℝ} (hg : 0 < g)
    (hgap : ∀ χ, ψ ⬝ᵥ χ = 0 → (qf (hamN H0sq occ4 v) ψ + g) * (χ ⬝ᵥ χ) ≤ qf (hamN H0sq occ4 v) χ)
    (hs : (v 0 - v 1) ^ 2 ≤ (v 0 - v 3) ^ 2) :
    ∀ ε : ℝ, |ε| * 2 ≤ g → IsGroundState (hamN H0sq occ4 (v + ε • ![1, -1, -1, 1])) ψ := by
  have hS : (hamN H0sq occ4 v).IsSymm := hamN_isSymm H0sq_isSymm occ4 v
  set r := Real.sqrt ((v 0 - v 3) ^ 2 + 4)
  have hp := ground_sq_minus hv rfl (Real.sqrt_pos.2 (by positivity))
    (Real.sq_sqrt (by positivity)) hs
  have hu := unique_of_gap hS hψ hN hg hgap hp
  set a := ψ ⬝ᵥ ![r - (v 0 - v 3), 2, 0, 0, -2, -(r + (v 0 - v 3))]
  have h1 := congrFun hu 1
  have h2 := congrFun hu 2
  have h3 := congrFun hu 3
  simp only [Pi.smul_apply, smul_eq_mul, Fin.isValue, cons_val_one, cons_val_zero] at h1
  have ha : a ≠ 0 := by
    intro ha; rw [ha, zero_mul] at h1; norm_num at h1
  have z2 : ψ 2 = 0 := by
    have h2' : (0 : ℝ) = a * ψ 2 := by simpa using h2
    rcases mul_eq_zero.1 h2'.symm with h | h
    · exact absurd h ha
    · exact h
  have z3 : ψ 3 = 0 := by
    have h3' : (0 : ℝ) = a * ψ 3 := by simpa using h3
    rcases mul_eq_zero.1 h3'.symm with h | h
    · exact absurd h ha
    · exact h
  intro ε hε
  refine persist_of_gap H0sq_isSymm hψ hN hgap (κ := 0) (m := 2) ?_ ?_ hε
  · intro c hc; fin_cases c
    all_goals first | exact absurd z2 hc | exact absurd z3 hc | simp [occ4, Fin.sum_univ_succ]
  · intro c; fin_cases c <;> norm_num [occ4, Fin.sum_univ_succ]

/-- **Every non-constant potential of the plane `v₀ + v₂ = v₁ + v₃` is exceptional** for two
fermions on the square (non-uniquely v-representable, `NonUV`), with no gap hypothesis. This
formalizes the plane of Penz and van Leeuwen (J. Chem. Phys. 155, 244111 (2021), Secs. III C and
IV B, Eqs. (45)–(49), Fig. 4), whose explicit states are `ground_sq_plus`, `ground_sq_minus`. -/
theorem square_plane_exceptional {v : Fin 4 → ℝ} (hv : v 0 + v 2 = v 1 + v 3)
    (hnc : ¬ ∃ k : ℝ, ∀ i, v i = k) : NonUV H0sq occ4 v :=
  square_plane_shared hv hnc

/-- **The uniform square is not exceptional**: a constant potential lies on the plane
`v₀ + v₂ = v₁ + v₃` but is not `NonUV`. With `square_plane_exceptional`: on the plane, exactly the
non-constant potentials are exceptional. -/
theorem square_const_not_exceptional (k : ℝ) : ¬ NonUV H0sq occ4 (fun _ => k) := by
  rintro ⟨ψ, v', h1, h2, h3⟩
  obtain ⟨c, hc⟩ := square_const_shared k h1 h2
  exact h3 ⟨c, hc⟩

/-- **The exceptional set of the square is not closed.** The potentials `(t, 0, 0, t)`, `t ≠ 0`, lie
on the plane and are exceptional (`square_plane_exceptional`); they tend to `0`, which is not
exceptional (`square_const_not_exceptional`). So the exceptional set is contained in a closed,
nowhere dense, null set (`square_generic_hk_ae`) but is not itself closed. -/
theorem square_exceptional_not_closed :
    ¬ IsClosed {v : Fin 4 → ℝ | NonUV H0sq occ4 v} := by
  intro hcl
  have hmem : ∀ n : ℕ, (1 / ((n : ℝ) + 1)) • (![1, 0, 0, 1] : Fin 4 → ℝ) ∈
      {v : Fin 4 → ℝ | NonUV H0sq occ4 v} := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact square_plane_exceptional
      (v := (1 / ((n : ℝ) + 1)) • ![1, 0, 0, 1]) (by simp) (by
        rintro ⟨k, hk⟩
        have e0 := hk 0
        have e1 := hk 1
        simp at e0 e1
        have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        linarith)
  have hlim : Filter.Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) • (![1, 0, 0, 1] : Fin 4 → ℝ))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have := h1.smul_const (![1, 0, 0, 1] : Fin 4 → ℝ)
    simpa using this
  exact square_const_not_exceptional 0 (hcl.mem_of_tendsto hlim (Filter.Eventually.of_forall hmem))

end DFT.Lattice.Genericity
