/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The Japanese bracket of a real number and the truncated norm

Weights used in Fourier-side Sobolev estimates: the bracket `⟨r⟩ = √(1 + r²)` of a real number
(applied to norms, so `⟨p⟩ = br ‖p‖`) and the truncated norm `|x|_M = min ‖x‖ M`, which regularizes
`|x|` at large momenta and still satisfies the triangle inequality.

## Main results

* `ForMathlib.tnorm_add_le`, `ForMathlib.abs_tnorm_sub_tnorm_le`: triangle and reverse triangle
  inequalities for the truncated norm.
* `ForMathlib.rpow_neg_mul_rpow_neg_le`: `z₁^{-a₁} z₂^{-a₂} ≤ z₁^{-(a₁+a₂)} + z₂^{-(a₁+a₂)}`.
* `ForMathlib.br_rpow_le_peetre`: `⟨p⟩^s ≤ 2^s (⟨P⟩^s + ⟨p + P⟩^s)`.
* `ForMathlib.tnorm_mul_br_le`: if `‖q‖ ≤ ‖p‖` then `|p|_M ⟨q⟩ ≤ ⟨p⟩ ⟨|q|_M⟩`.
* `ForMathlib.norm_sum_le_sqrt_card_mul`: `‖∑ᵢ pᵢ‖ ≤ √(card ι) ‖p‖` for the `L²` norm on `ι → E`.

## References

* A. B. Lauritsen, M. Lewin, J. Oldenburg, *Sobolev theory for the inverse problem of
  time-dependent density functional theory on the torus*, arXiv:2611.22942, Sec. 3
  (Notation 3.1, (3.1), proofs of Lemmas 3.3, 3.4, 3.8).
-/

namespace ForMathlib

open Real

/-- The Japanese bracket `⟨r⟩ = √(1 + r²)` of a real number. -/
noncomputable def br (r : ℝ) : ℝ := √(1 + r ^ 2)

/-- The truncated norm `|x|_M = min ‖x‖ M`. -/
noncomputable def tnorm {E : Type*} [Norm E] (M : ℝ) (x : E) : ℝ := min ‖x‖ M

section Bracket

lemma br_sq (r : ℝ) : br r ^ 2 = 1 + r ^ 2 := by
  rw [br, sq_sqrt (by positivity)]

lemma one_le_br (r : ℝ) : 1 ≤ br r := by
  rw [br, one_le_sqrt]
  nlinarith [sq_nonneg r]

lemma br_pos (r : ℝ) : 0 < br r := by
  linarith [one_le_br r]

lemma abs_le_br (r : ℝ) : |r| ≤ br r := by
  rw [br, ← sqrt_sq_eq_abs]
  exact sqrt_le_sqrt (by linarith)

lemma le_br (r : ℝ) : r ≤ br r := (le_abs_self r).trans (abs_le_br r)

lemma br_le_br {r r' : ℝ} (h0 : 0 ≤ r) (h : r ≤ r') : br r ≤ br r' := by
  unfold br
  gcongr

lemma br_le_one_add (r : ℝ) (h : 0 ≤ r) : br r ≤ 1 + r := by
  rw [br, sqrt_le_left (by linarith)]
  nlinarith

/-- `⟨a + b⟩ ≤ ⟨a⟩ + ⟨b⟩` for nonnegative `a, b`. -/
lemma br_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : br (a + b) ≤ br a + br b := by
  rw [br, sqrt_le_left (by linarith [br_pos a, br_pos b])]
  have h1 := br_sq a
  have h2 := br_sq b
  have hab : a ≤ br a := (le_abs_self a).trans (abs_le_br a)
  have hbb : b ≤ br b := (le_abs_self b).trans (abs_le_br b)
  have := mul_le_mul hab hbb hb (ha.trans hab)
  nlinarith

end Bracket

section TruncatedNorm

variable {E : Type*} [SeminormedAddCommGroup E]

lemma tnorm_le_norm (M : ℝ) (x : E) : tnorm M x ≤ ‖x‖ := min_le_left _ _

lemma tnorm_le (M : ℝ) (x : E) : tnorm M x ≤ M := min_le_right _ _

lemma tnorm_nonneg {M : ℝ} (hM : 0 ≤ M) (x : E) : 0 ≤ tnorm M x := by
  exact le_min (norm_nonneg x) hM

lemma tnorm_le_tnorm {M : ℝ} {x y : E} (h : ‖x‖ ≤ ‖y‖) : tnorm M x ≤ tnorm M y := by
  exact min_le_min_right M h

lemma tnorm_neg (M : ℝ) (x : E) : tnorm M (-x) = tnorm M x := by
  unfold tnorm
  rw [norm_neg]

/-- Triangle inequality for the truncated norm. -/
theorem tnorm_add_le {M : ℝ} (hM : 0 ≤ M) (x y : E) : tnorm M (x + y) ≤ tnorm M x + tnorm M y := by
  unfold tnorm
  rcases le_total ‖x‖ M with hx | hx <;> rcases le_total ‖y‖ M with hy | hy
  · rw [min_eq_left hx, min_eq_left hy]
    exact (min_le_left _ _).trans (norm_add_le x y)
  · rw [min_eq_right hy]
    exact (min_le_right _ _).trans (by linarith [le_min (norm_nonneg x) hM])
  · rw [min_eq_right hx]
    exact (min_le_right _ _).trans (by linarith [le_min (norm_nonneg y) hM])
  · rw [min_eq_right hx, min_eq_right hy]
    exact (min_le_right _ _).trans (by linarith)

/-- Reverse triangle inequality for the truncated norm. -/
theorem abs_tnorm_sub_tnorm_le {M : ℝ} (hM : 0 ≤ M) (x y : E) :
    |tnorm M x - tnorm M y| ≤ tnorm M (x - y) := by
  have h1 := tnorm_add_le hM (x - y) y
  have h2 := tnorm_add_le hM x (-(x - y))
  rw [sub_add_cancel] at h1
  rw [show x + -(x - y) = y by abel] at h2
  have h3 : tnorm M (-(x - y)) = tnorm M (x - y) := tnorm_neg M (x - y)
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- If `‖q‖ ≤ ‖p‖` then `|p|_M ⟨q⟩ ≤ ⟨p⟩ ⟨|q|_M⟩` (proof of Lemma 3.8, case `|p| > |P - p|`). -/
theorem tnorm_mul_br_le {M : ℝ} (hM : 0 ≤ M) {p q : E} (h : ‖q‖ ≤ ‖p‖) :
    tnorm M p * br ‖q‖ ≤ br ‖p‖ * br (tnorm M q) := by
  have hp := br_pos ‖p‖
  rcases le_total ‖q‖ M with hq | hq
  · rw [show tnorm M q = ‖q‖ from min_eq_left hq]
    refine mul_le_mul_of_nonneg_right ?_ (br_pos _).le
    exact (tnorm_le_norm M p).trans ((le_abs_self _).trans (abs_le_br _))
  · have hpM : M ≤ ‖p‖ := hq.trans h
    have hMb : M ≤ br M := (le_abs_self M).trans (abs_le_br M)
    rw [show tnorm M q = M from min_eq_right hq, show tnorm M p = M from min_eq_right hpM]
    calc M * br ‖q‖ ≤ br M * br ‖p‖ :=
          mul_le_mul hMb (br_le_br (norm_nonneg q) h)
            (br_pos _).le (hM.trans hMb)
      _ = br ‖p‖ * br M := mul_comm _ _

end TruncatedNorm

/-- Inequality (3.1): for `z₁, z₂ > 0` and `a₁, a₂ ≥ 0`,
`z₁^{-a₁} z₂^{-a₂} ≤ z₁^{-(a₁+a₂)} + z₂^{-(a₁+a₂)}`. -/
theorem rpow_neg_mul_rpow_neg_le {z₁ z₂ a₁ a₂ : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (ha₁ : 0 ≤ a₁)
    (ha₂ : 0 ≤ a₂) :
    z₁ ^ (-a₁) * z₂ ^ (-a₂) ≤ z₁ ^ (-(a₁ + a₂)) + z₂ ^ (-(a₁ + a₂)) := by
  have e₁ : z₁ ^ (-(a₁ + a₂)) = z₁ ^ (-a₁) * z₁ ^ (-a₂) := by
    rw [neg_add, rpow_add hz₁]
  have e₂ : z₂ ^ (-(a₁ + a₂)) = z₂ ^ (-a₁) * z₂ ^ (-a₂) := by
    rw [neg_add, rpow_add hz₂]
  have p₁ : 0 ≤ z₁ ^ (-(a₁ + a₂)) := (rpow_pos_of_pos hz₁ _).le
  have p₂ : 0 ≤ z₂ ^ (-(a₁ + a₂)) := (rpow_pos_of_pos hz₂ _).le
  rcases le_total z₁ z₂ with h | h
  · have : z₂ ^ (-a₂) ≤ z₁ ^ (-a₂) := rpow_le_rpow_of_nonpos hz₁ h (by linarith)
    have := mul_le_mul_of_nonneg_left this (rpow_pos_of_pos hz₁ (-a₁)).le
    linarith
  · have : z₁ ^ (-a₁) ≤ z₂ ^ (-a₁) := rpow_le_rpow_of_nonpos hz₂ h (by linarith)
    have := mul_le_mul_of_nonneg_right this (rpow_pos_of_pos hz₂ (-a₂)).le
    linarith

/-- Peetre-type bound used in Lemma 3.3: `⟨p⟩^s ≤ 2^s (⟨P⟩^s + ⟨p + P⟩^s)` for `s ≥ 0`. -/
theorem br_rpow_le_peetre {E : Type*} [SeminormedAddCommGroup E] {s : ℝ} (hs : 0 ≤ s) (p P : E) :
    br ‖p‖ ^ s ≤ 2 ^ s * (br ‖P‖ ^ s + br ‖p + P‖ ^ s) := by
  have hn : ‖p‖ ≤ ‖P‖ + ‖p + P‖ := by
    have := norm_sub_le (p + P) P
    rw [add_sub_cancel_right] at this
    linarith
  have h1 : br ‖p‖ ≤ br ‖P‖ + br ‖p + P‖ :=
    (br_le_br (norm_nonneg _) hn).trans (br_add_le (norm_nonneg _) (norm_nonneg _))
  have hx := (br_pos ‖P‖).le
  have hy := (br_pos ‖p + P‖).le
  have h2 : br ‖p‖ ≤ 2 * max (br ‖P‖) (br ‖p + P‖) := by
    linarith [le_max_left (br ‖P‖) (br ‖p + P‖), le_max_right (br ‖P‖) (br ‖p + P‖)]
  calc br ‖p‖ ^ s ≤ (2 * max (br ‖P‖) (br ‖p + P‖)) ^ s :=
        rpow_le_rpow (br_pos _).le h2 hs
    _ = 2 ^ s * max (br ‖P‖) (br ‖p + P‖) ^ s := mul_rpow (by norm_num) (le_max_of_le_left hx)
    _ ≤ 2 ^ s * (br ‖P‖ ^ s + br ‖p + P‖ ^ s) := by
        gcongr
        rcases le_total (br ‖P‖) (br ‖p + P‖) with h | h
        · rw [max_eq_right h]
          linarith [rpow_nonneg hx s]
        · rw [max_eq_left h]
          linarith [rpow_nonneg hy s]

/-- The total of `N` vectors is controlled by the `L²` norm: `‖∑ᵢ pᵢ‖ ≤ √N ‖p‖`. -/
theorem norm_sum_le_sqrt_card_mul {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (p : PiLp 2 (fun _ : ι => E)) :
    ‖∑ i, p i‖ ≤ √(Fintype.card ι) * ‖p‖ := by
  rw [PiLp.norm_eq_of_L2, ← sqrt_mul (Nat.cast_nonneg _)]
  refine (norm_sum_le _ _).trans ?_
  refine le_sqrt_of_sq_le ?_
  have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖p i‖)
  simpa using this

end ForMathlib
