/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Basic

/-!
# Elementary real and complex inequalities

Scalar inequalities and identities used in the momentum-space proof of Theorem 2.6 of
arXiv:2611.22942 (`DFT/Continuum/Torus/TimeDependent/Density`), from where they were moved; the names keep the
namespace `DFT.Continuum.Torus.TDDFT` until upstreamed.

## Main results

* `one_add_pow_le`: `(1 + x)^s ≤ 2^s (1 + x^s)`; `one_body_split`: the splitting of the weight
  used for Lemma 3.4.
* `rg_xi_core`, `rg_xi_real`: the real-variable core of the symbol bound (3.14) of Lemma 3.8.
* Square roots (`nx_sqrt_add_le`, `nx_sqrt_mul_le`, `ne_le_of_sq_le`, ...), truncations
  (`rg_min_le_mul`, `rg_abs_min_sub_le`, `rg_trunc_swap`) and complex norms (`qb_norm_sq_four`,
  `vc_norm_sq_le`, ...).
-/

namespace DFT.Continuum.Torus.TDDFT

variable {D N : ℕ}

section

open Complex Filter Set Topology
open scoped ComplexConjugate

/-- `‖a - b‖² ≤ 2‖a‖² + 2‖b‖²`. -/
theorem norm_sub_sq_le (a b : ℂ) : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  nlinarith [norm_sub_le a b, norm_nonneg (a - b), norm_nonneg a, norm_nonneg b,
    sq_nonneg (‖a‖ - ‖b‖)]

/-- `‖a + b‖² ≤ 2‖a‖² + 2‖b‖²`. -/
theorem norm_add_sq_le (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  nlinarith [norm_add_le a b, norm_nonneg (a + b), norm_nonneg a, norm_nonneg b,
    sq_nonneg (‖a‖ - ‖b‖)]

end

section

open scoped ComplexConjugate

/-- `(1 + x)² ≤ 2 (1 + x²)`. -/
theorem du_one_add_sq_le (x : ℝ) : (1 + x) ^ 2 ≤ 2 * (1 + x ^ 2) := by
  nlinarith [sq_nonneg (x - 1)]

end

section

open Set
open scoped ComplexConjugate

/-- `|Re(conj a · b)| ≤ |a| |b|`. -/
theorem du_abs_re_conj_mul_le (a b : ℂ) : |(conj a * b).re| ≤ ‖a‖ * ‖b‖ :=
  (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])

/-- The derivative of one mode energy `(1 + c)|a|² + |b|²` along `a' = b`,
`b' = -c a - 2k₁ - 2k₂`: the `c` terms cancel. -/
theorem du_mode_identity (c : ℝ) (a b k₁ k₂ : ℂ) :
    (1 + c) * (2 * (b * conj a).re) + 2 * ((-((c : ℂ) * a) - 2 * k₁ - 2 * k₂) * conj b).re
      = 2 * (conj a * b).re - 4 * (conj b * k₁).re - 4 * (conj b * k₂).re := by
  simp only [Complex.mul_re, Complex.sub_re, Complex.neg_re, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.neg_im, Complex.sub_im]
  norm_num
  ring

end

section

open Complex Filter Set Topology
open scoped ComplexConjugate

/-- `T ≤ √κ √x √y √z` from `T² ≤ κ x y z`. -/
theorem ne_le_sqrt4 {T κ x y z : ℝ} (hκ : 0 ≤ κ) (hx : 0 ≤ x) (hy : 0 ≤ y) (_hz : 0 ≤ z)
    (h : T ^ 2 ≤ κ * x * y * z) : T ≤ √κ * √x * √y * √z := by
  calc T ≤ |T| := le_abs_self T
    _ = √(T ^ 2) := (Real.sqrt_sq_eq_abs T).symm
    _ ≤ √(κ * x * y * z) := Real.sqrt_le_sqrt h
    _ = √κ * √x * √y * √z := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul hκ]

/-- `T ≤ √κ √x e` from `T² ≤ κ x e e`. -/
theorem ne_le_sqrt_e {T κ x e : ℝ} (hκ : 0 ≤ κ) (hx : 0 ≤ x) (he : 0 ≤ e)
    (h : T ^ 2 ≤ κ * x * e * e) : T ≤ √κ * √x * e := by
  have := ne_le_sqrt4 hκ hx he he h
  rwa [mul_assoc (√κ * √x), Real.mul_self_sqrt he] at this

end

section

open Complex Filter Set Topology
open scoped ComplexConjugate

theorem ne_sqrt_le_one_add {x : ℝ} (hx : 0 ≤ x) : √x ≤ 1 + x :=
  Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩

theorem ne_sq_sum6 (x1 x2 x3 x4 x5 x6 : ℝ) :
    (x1 + x2 + x3 + x4 + x5 + x6) ^ 2
      ≤ 6 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 + x5 ^ 2 + x6 ^ 2) := by
  nlinarith [sq_nonneg (x1 - x2), sq_nonneg (x1 - x3), sq_nonneg (x1 - x4), sq_nonneg (x1 - x5),
    sq_nonneg (x1 - x6), sq_nonneg (x2 - x3), sq_nonneg (x2 - x4), sq_nonneg (x2 - x5),
    sq_nonneg (x2 - x6), sq_nonneg (x3 - x4), sq_nonneg (x3 - x5), sq_nonneg (x3 - x6),
    sq_nonneg (x4 - x5), sq_nonneg (x4 - x6), sq_nonneg (x5 - x6)]

end

section

open Complex Filter Set Topology Metric
open scoped ComplexConjugate

/-- Young: `a X - μ X²/2 ≤ a²/(2μ)`. -/
theorem nx_young {μ : ℝ} (hμ : 0 < μ) (a X : ℝ) : a * X - μ * X ^ 2 / 2 ≤ a ^ 2 / (2 * μ) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (μ * X - a)]

end

section

open Complex Filter Set Topology
open scoped ComplexConjugate

/-- `√(a + b) ≤ √a + √b`. -/
theorem nx_sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a + b) ≤ √a + √b := by
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity,
    by nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]⟩

/-- `√a √b ≤ (a + b) / 2`. -/
theorem nx_sqrt_mul_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √a * √b ≤ (a + b) / 2 := by
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, sq_nonneg (√a - √b)]

/-- `√(c R²) = √c R` for `R ≥ 0`. -/
theorem nx_sqrt_mul_sq {c R : ℝ} (hc : 0 ≤ c) (hR : 0 ≤ R) : √(c * R ^ 2) = √c * R := by
  rw [Real.sqrt_mul hc, Real.sqrt_sq hR]

end

section

open Complex Filter Set Topology
open scoped ComplexConjugate

/-- `(1 + z)² ≤ 2 + 2 z²`. -/
theorem nx_one_add_sq_le2 (z : ℝ) : (1 + z) ^ 2 ≤ 2 + 2 * z ^ 2 := by
  nlinarith [sq_nonneg (z - 1)]

end

section

/-- Comparison of the two Sobolev weights for a nonnegative real exponent. -/
theorem paper_aux_rpow_le {x σ : ℝ} (hx : 0 ≤ x) (hσ : 0 ≤ σ) :
    (1 + x) ^ σ ≤ 2 ^ σ * (1 + x ^ σ) := by
  have hxσ := Real.rpow_nonneg hx σ
  rcases le_total x 1 with h | h
  · calc (1 + x) ^ σ ≤ 2 ^ σ := Real.rpow_le_rpow (by linarith) (by linarith) hσ
      _ ≤ 2 ^ σ * (1 + x ^ σ) := le_mul_of_one_le_right (by positivity) (by linarith)
  · calc (1 + x) ^ σ ≤ (2 * x) ^ σ := Real.rpow_le_rpow (by linarith) (by linarith) hσ
      _ = 2 ^ σ * x ^ σ := Real.mul_rpow (by norm_num) hx
      _ ≤ 2 ^ σ * (1 + x ^ σ) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- `(1 + x)^s ≤ 2^s (1 + x^s)` for `x ≥ 0`. -/
theorem one_add_pow_le {x : ℝ} (hx : 0 ≤ x) (s : ℕ) : (1 + x) ^ s ≤ 2 ^ s * (1 + x ^ s) := by
  simpa only [Real.rpow_natCast] using paper_aux_rpow_le hx (Nat.cast_nonneg s : (0 : ℝ) ≤ s)

/-- The splitting behind Lemma 3.4: for brackets `X = ⟨p⃗⟩²`, `Y = ⟨r⃗⟩²`, `Q = ⟨q⟩²`, `Z = ⟨R⟩²`
with `X ≤ 2Y + 2Q`, `Z ≤ cY`, and `0 ≤ s ≤ s₁`, `0 ≤ s₂`, `σ = s₁ + s₂`:
`X^{s/2} ≤ 2^s (1 + c^{s/2}) Q^{s₁/2} Z^{s₂/2} Y^{s/2} (Q^{-σ/2} + Z^{-σ/2})`. -/
theorem one_body_split {s s₁ s₂ σ c X Y Q Z : ℝ} (hs : 0 ≤ s) (h₁ : s ≤ s₁) (h₂ : 0 ≤ s₂)
    (hσ : σ = s₁ + s₂) (hc : 1 ≤ c) (hY : 1 ≤ Y) (hQ : 1 ≤ Q) (hZ : 1 ≤ Z) (hX0 : 0 ≤ X)
    (hX : X ≤ 2 * Y + 2 * Q) (hZY : Z ≤ c * Y) :
    X ^ (s / 2) ≤ 2 ^ s * (1 + c ^ (s / 2)) * (Q ^ (s₁ / 2) * Z ^ (s₂ / 2) * Y ^ (s / 2))
      * (Q ^ (-σ / 2) + Z ^ (-σ / 2)) := by
  have hY0 : 0 < Y := by linarith
  have hQ0 : 0 < Q := by linarith
  have hZ0 : 0 < Z := by linarith
  have hs2 : 0 ≤ s / 2 := by linarith
  -- `X^{s/2} ≤ 2^s (Y^{s/2} + Q^{s/2})`
  have h4 : ∀ t, 1 ≤ t → X ≤ 4 * t → X ^ (s / 2) ≤ 2 ^ s * t ^ (s / 2) := by
    intro t ht hXt
    calc X ^ (s / 2) ≤ (4 * t) ^ (s / 2) := Real.rpow_le_rpow hX0 hXt hs2
      _ = 2 ^ s * t ^ (s / 2) := by
        rw [Real.mul_rpow (by norm_num) (by linarith)]
        congr 1
        rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        ring_nf
  have hYs : 0 ≤ Y ^ (s / 2) := Real.rpow_nonneg hY0.le _
  have hQs : 0 ≤ Q ^ (s / 2) := Real.rpow_nonneg hQ0.le _
  have hA : X ^ (s / 2) ≤ 2 ^ s * (Y ^ (s / 2) + Q ^ (s / 2)) := by
    rcases le_total Y Q with hYQ | hYQ
    · calc X ^ (s / 2) ≤ 2 ^ s * Q ^ (s / 2) := h4 Q hQ (by linarith)
        _ ≤ _ := by gcongr; linarith
    · calc X ^ (s / 2) ≤ 2 ^ s * Y ^ (s / 2) := h4 Y hY (by linarith)
        _ ≤ _ := by gcongr; linarith
  -- the splitting weight `E ≥ max(1, (Q/Z)^{s/2})`
  set E := Q ^ (s₁ / 2) * Z ^ (s₂ / 2) * (Q ^ (-σ / 2) + Z ^ (-σ / 2)) with hE
  have hQσ : 0 ≤ Q ^ (-σ / 2) := Real.rpow_nonneg hQ0.le _
  have hZσ : 0 ≤ Z ^ (-σ / 2) := Real.rpow_nonneg hZ0.le _
  have hQZ : 0 ≤ Q ^ (s₁ / 2) * Z ^ (s₂ / 2) := by positivity
  have hcY : (c * Y) ^ (s / 2) = c ^ (s / 2) * Y ^ (s / 2) :=
    Real.mul_rpow (by linarith) hY0.le
  have hcs : 0 ≤ c ^ (s / 2) := Real.rpow_nonneg (by linarith) _
  have hB : 1 ≤ E ∧ Q ^ (s / 2) ≤ c ^ (s / 2) * E * Y ^ (s / 2) := by
    rcases le_total Q Z with hle | hle
    · have e0 : Q ^ (s₁ / 2) * Q ^ (-σ / 2) = (Q ^ (s₂ / 2))⁻¹ := by
        rw [← Real.rpow_add hQ0, ← Real.rpow_neg hQ0.le]; congr 1; rw [hσ]; ring
      have e1 : Q ^ (s₁ / 2) * Z ^ (s₂ / 2) * Q ^ (-σ / 2) = Z ^ (s₂ / 2) / Q ^ (s₂ / 2) := by
        rw [mul_right_comm, e0]; exact (div_eq_inv_mul (Z ^ (s₂ / 2)) (Q ^ (s₂ / 2))).symm
      have h1 : 1 ≤ Z ^ (s₂ / 2) / Q ^ (s₂ / 2) := by
        rw [one_le_div (Real.rpow_pos_of_pos hQ0 _)]
        exact Real.rpow_le_rpow hQ0.le hle (by linarith)
      have hE1 : 1 ≤ E := by
        refine h1.trans ?_
        rw [← e1, hE, mul_add]
        exact le_add_of_nonneg_right (mul_nonneg hQZ hZσ)
      refine ⟨hE1, ?_⟩
      calc Q ^ (s / 2) ≤ Z ^ (s / 2) := Real.rpow_le_rpow hQ0.le hle hs2
        _ ≤ (c * Y) ^ (s / 2) := Real.rpow_le_rpow hZ0.le hZY hs2
        _ = c ^ (s / 2) * 1 * Y ^ (s / 2) := by rw [hcY]; ring
        _ ≤ c ^ (s / 2) * E * Y ^ (s / 2) := by gcongr
    · have e0 : Z ^ (s₂ / 2) * Z ^ (-σ / 2) = (Z ^ (s₁ / 2))⁻¹ := by
        rw [← Real.rpow_add hZ0, ← Real.rpow_neg hZ0.le]; congr 1; rw [hσ]; ring
      have e1 : Q ^ (s₁ / 2) * Z ^ (s₂ / 2) * Z ^ (-σ / 2) = (Q / Z) ^ (s₁ / 2) := by
        rw [mul_assoc, e0, Real.div_rpow hQ0.le hZ0.le]
        exact (div_eq_mul_inv (Q ^ (s₁ / 2)) (Z ^ (s₁ / 2))).symm
      have hQZ1 : 1 ≤ Q / Z := by rw [one_le_div hZ0]; exact hle
      have h2 : (Q / Z) ^ (s / 2) ≤ E := by
        refine (Real.rpow_le_rpow_of_exponent_le hQZ1 (show s / 2 ≤ s₁ / 2 by linarith)).trans ?_
        rw [← e1, hE, mul_add]
        exact le_add_of_nonneg_left (mul_nonneg hQZ hQσ)
      have h1 : 1 ≤ (Q / Z) ^ (s / 2) := Real.one_le_rpow hQZ1 hs2
      refine ⟨h1.trans h2, ?_⟩
      have hZs : 0 ≤ Z ^ (s / 2) := Real.rpow_nonneg hZ0.le _
      calc Q ^ (s / 2) = (Q / Z) ^ (s / 2) * Z ^ (s / 2) := by
            rw [Real.div_rpow hQ0.le hZ0.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hZ0 _).ne']
        _ ≤ E * (c * Y) ^ (s / 2) := by
            gcongr
        _ = c ^ (s / 2) * E * Y ^ (s / 2) := by rw [hcY]; ring
  obtain ⟨hE1, hQE⟩ := hB
  have h2s : (0 : ℝ) ≤ 2 ^ s := Real.rpow_nonneg (by norm_num) _
  calc X ^ (s / 2) ≤ 2 ^ s * (Y ^ (s / 2) + Q ^ (s / 2)) := hA
    _ ≤ 2 ^ s * (E * Y ^ (s / 2) + c ^ (s / 2) * E * Y ^ (s / 2)) := by
        gcongr
        exact le_mul_of_one_le_left hYs hE1
    _ = _ := by rw [hE]; ring

end

section

open Complex Filter Set Topology
open scoped ComplexConjugate

/-- `x ≤ √c e` from `x² ≤ c e²`, `e ≥ 0`. -/
theorem ne_le_of_sq_le {x c e : ℝ} (he : 0 ≤ e) (h : x ^ 2 ≤ c * e ^ 2) : x ≤ √c * e :=
  calc x ≤ |x| := le_abs_self x
    _ = √(x ^ 2) := (Real.sqrt_sq_eq_abs x).symm
    _ ≤ √(c * e ^ 2) := Real.sqrt_le_sqrt h
    _ = √c * e := by rw [Real.sqrt_mul' c (sq_nonneg e), Real.sqrt_sq he]

end

section

open Filter Set Topology Complex
open scoped ComplexConjugate

/-- `‖x + y‖² ≤ 2‖x‖² + 2‖y‖²` with `x = c (u + v)`: `≤ 4|c|²(‖u‖² + ‖v‖²)`-type bound. -/
theorem qb_norm_sq_four (c d u v w z : ℂ) :
    ‖c * (u + v) + d * (w + z)‖ ^ 2
      ≤ 4 * ‖c‖ ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) + 4 * ‖d‖ ^ 2 * (‖w‖ ^ 2 + ‖z‖ ^ 2) := by
  have h1 := norm_add_sq_le (c * (u + v)) (d * (w + z))
  have h2 := norm_add_sq_le u v
  have h3 := norm_add_sq_le w z
  rw [norm_mul, norm_mul, mul_pow, mul_pow] at h1
  have := sq_nonneg ‖c‖
  have := sq_nonneg ‖d‖
  nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖c‖),
    mul_le_mul_of_nonneg_left h3 (sq_nonneg ‖d‖)]

end

section

open Complex Filter Set Topology
open scoped ComplexConjugate

theorem rg_natCast_mul_im (z : ℂ) : ((N : ℂ) * z).im = N * z.im := by
  rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im]; ring

end

section

open Set

/-- `min(a, M) ≤ k min(b, M)` from `a ≤ k b`, `k ≥ 1`. -/
theorem rg_min_le_mul {a b k M : ℝ} (hk : 1 ≤ k) (hM : 0 ≤ M) (h : a ≤ k * b) :
    min a M ≤ k * min b M := by
  rcases le_total b M with hbM | hbM
  · rw [min_eq_left hbM]; exact (min_le_left _ _).trans h
  · rw [min_eq_right hbM]; exact (min_le_right _ _).trans (by nlinarith)

/-- `|min(a, M) - min(c, M)| ≤ min(e, M)` from `|a - c| ≤ e`, for `a, c ≥ 0`. -/
theorem rg_abs_min_sub_le {a c e M : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hM : 0 ≤ M)
    (h : |a - c| ≤ e) : |min a M - min c M| ≤ min e M := by
  refine le_min ((abs_min_sub_min_le_max a M c M).trans ?_) ?_
  · simp only [sub_self, abs_zero]; exact max_le h ((abs_nonneg _).trans h)
  · rw [abs_le]
    constructor <;> [linarith [min_le_right c M, le_min ha hM];
      linarith [min_le_right a M, le_min hc hM]]

/-- If `Y ≤ Q` then `min(Q, M)² (1 + Y²) ≤ (1 + Q²)(1 + min(Y, M)²)`. -/
theorem rg_trunc_swap {Y Q M : ℝ} (hY : 0 ≤ Y) (hM : 0 ≤ M) (hYQ : Y ≤ Q) :
    min Q M ^ 2 * (1 + Y ^ 2) ≤ (1 + Q ^ 2) * (1 + min Y M ^ 2) := by
  rcases le_total Y M with h1 | h1
  · rw [min_eq_left h1]
    have hz : min Q M ^ 2 ≤ Q ^ 2 :=
      pow_le_pow_left₀ (le_min (hY.trans hYQ) hM) (min_le_left _ _) 2
    nlinarith [sq_nonneg Y]
  · rw [min_eq_right h1, min_eq_right (h1.trans hYQ)]
    nlinarith [sq_nonneg M, mul_le_mul hYQ hYQ hY (hY.trans hYQ), sq_nonneg Q]

/-- `|a⁴ - c⁴| = |a - c| (a + c)(a² + c²)` for `a, c ≥ 0`. -/
theorem rg_abs_pow4_sub {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    |a ^ 4 - c ^ 4| = |a - c| * ((a + c) * (a ^ 2 + c ^ 2)) := by
  rw [show a ^ 4 - c ^ 4 = (a - c) * ((a + c) * (a ^ 2 + c ^ 2)) by ring, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (a + c) * (a ^ 2 + c ^ 2))]

/-- From `w² ≤ c² e²` (`c, e ≥ 0`): `w ≤ c e`. -/
theorem rg_le_of_sq_le_sq {w c e : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e) (h : w ^ 2 ≤ (c * e) ^ 2) :
    w ≤ c * e :=
  (abs_le_of_sq_le_sq' h (by positivity)).2

/-- `(a + c)(a² + c²) ≤ (1 + k)(1 + k²) a³` from `0 ≤ c ≤ k a`. -/
theorem rg_sum_mul_sq_le {a c k : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hk : 0 ≤ k) (h : c ≤ k * a) :
    (a + c) * (a ^ 2 + c ^ 2) ≤ (1 + k) * (1 + k ^ 2) * a ^ 3 := by
  have h1 : a + c ≤ (1 + k) * a := by linarith
  have h2 : a ^ 2 + c ^ 2 ≤ (1 + k ^ 2) * a ^ 2 := by
    have := pow_le_pow_left₀ hc h 2
    nlinarith only [this]
  calc (a + c) * (a ^ 2 + c ^ 2) ≤ ((1 + k) * a) * ((1 + k ^ 2) * a ^ 2) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = _ := by ring

/-- `u ≤ v` from `v² = 1 + u²`, `v ≥ 0`. -/
theorem rg_le_bracket {u v : ℝ} (hv : v ^ 2 = 1 + u ^ 2) (hv0 : 0 ≤ v) : u ≤ v ∧ 1 ≤ v :=
  ⟨(abs_le_of_sq_le_sq' (by rw [hv]; linarith) hv0).2,
    (abs_le_of_sq_le_sq' (by rw [hv]; nlinarith only [sq_nonneg u]) hv0).2⟩

/-- `v' ≤ k v` from `0 ≤ u' ≤ k u`, `k ≥ 1`, `v² = 1 + u²`, `v'² = 1 + u'²`. -/
theorem rg_bracket_le {u u' k v v' : ℝ} (hu' : 0 ≤ u') (h : u' ≤ k * u) (hk : 1 ≤ k)
    (hv : v ^ 2 = 1 + u ^ 2) (hv0 : 0 ≤ v) (hv' : v' ^ 2 = 1 + u' ^ 2) : v' ≤ k * v := by
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  have h2 := pow_le_pow_left₀ hu' h 2
  calc v' ^ 2 = 1 + u' ^ 2 := hv'
    _ ≤ 1 + (k * u) ^ 2 := by linarith
    _ ≤ k ^ 2 * (1 + u ^ 2) := by nlinarith only [hk, sq_nonneg u]
    _ = (k * v) ^ 2 := by rw [mul_pow, hv]

/-- **The core of (3.14)**, for real numbers, in the case `Y ≤ X`. Here `u, u'` stand for `|p⃗|`,
`|p⃗'|`, `X, Y, Q` for `|P|, |P - q|, |q|`, `n` for `√N`, `v, v'` for `⟨p⃗⟩, ⟨p⃗'⟩`. The bound is
`|Ξ| (1 + Y²) ≤ C v v' (1 + x²)(1 + y²)((1 + Y²) + (1 + Q²))`, `x, y = min(X, M), min(Y, M)`. -/
theorem rg_xi_core {u u' X Y Q M n K v v' : ℝ} (hu' : 0 ≤ u') (hX : 0 ≤ X)
    (hY : 0 ≤ Y) (hQ : 0 ≤ Q) (hM : 0 ≤ M) (hn : 1 ≤ n) (hK : 0 ≤ K)
    (hv : v ^ 2 = 1 + u ^ 2) (hv0 : 0 ≤ v) (hv' : v' ^ 2 = 1 + u' ^ 2) (hv'0 : 0 ≤ v')
    (hXY : |X - Y| ≤ Q) (hQXY : Q ≤ X + Y) (hXu : X ≤ n * u) (hYu : Y ≤ n * u')
    (hd : |u ^ 2 - u' ^ 2| ≤ Q * (u + u')) (hu'Q : u' ≤ u + Q) (hYX : Y ≤ X) :
    |(u ^ 2 + K) * (min X M ^ 4 - min Q M ^ 4) - (u' ^ 2 + K) * (min Y M ^ 4 - min Q M ^ 4)|
        * (1 + Y ^ 2)
      ≤ (60 * (n + 1) ^ 2 * (1 + K)) * (v * v' * (1 + min X M ^ 2) * (1 + min Y M ^ 2))
        * ((1 + Y ^ 2) + (1 + Q ^ 2)) := by
  set x := min X M with hxdef
  set y := min Y M with hydef
  set z := min Q M with hzdef
  have hx : 0 ≤ x := le_min hX hM
  have hy : 0 ≤ y := le_min hY hM
  have hz : 0 ≤ z := le_min hQ hM
  have hn0 : 0 ≤ n := by linarith
  have hXY' := abs_le.mp hXY
  -- truncated comparisons
  have hXQ : |X - Q| ≤ Y := by rw [abs_le]; constructor <;> linarith
  have F1 : |x - z| ≤ y := rg_abs_min_sub_le hX hQ hM hXQ
  have F2 : z ≤ 2 * x := rg_min_le_mul (by norm_num) hM (by linarith)
  have F3 : |x - y| ≤ z := rg_abs_min_sub_le hX hY hM hXY
  have F4 : y ≤ x := min_le_min_right M hYX
  obtain ⟨hu_v, -⟩ := rg_le_bracket hv hv0
  obtain ⟨hu'_v', -⟩ := rg_le_bracket hv' hv'0
  have hu'u : u' ≤ (1 + 2 * n) * u := by linarith
  have hv'v : v' ≤ (1 + 2 * n) * v := rg_bracket_le hu' hu'u (by linarith) hv hv0 hv'
  -- the two factors
  have E1 : |x ^ 4 - z ^ 4| ≤ 15 * (x ^ 3 * y) := by
    rw [rg_abs_pow4_sub hx hz]
    have h := rg_sum_mul_sq_le hx hz (by norm_num) F2
    calc |x - z| * ((x + z) * (x ^ 2 + z ^ 2)) ≤ y * ((1 + 2) * (1 + 2 ^ 2) * x ^ 3) :=
          mul_le_mul F1 h (by positivity) hy
      _ = _ := by ring
  have E2 : |x ^ 4 - y ^ 4| ≤ 4 * (x ^ 3 * z) := by
    rw [rg_abs_pow4_sub hx hy]
    have h := rg_sum_mul_sq_le hx hy (by norm_num) (by linarith : y ≤ 1 * x)
    calc |x - y| * ((x + y) * (x ^ 2 + y ^ 2)) ≤ z * ((1 + 1) * (1 + 1 ^ 2) * x ^ 3) :=
          mul_le_mul F3 h (by positivity) hz
      _ = _ := by ring
  have hdv : |u ^ 2 - u' ^ 2| ≤ Q * ((2 + 2 * n) * v) := by
    refine hd.trans (mul_le_mul_of_nonneg_left ?_ hQ)
    have := mul_le_mul_of_nonneg_left hu_v (by linarith : (0 : ℝ) ≤ 1 + 2 * n)
    linarith
  have hKv : u' ^ 2 + K ≤ (1 + K) * (1 + 2 * n) * (v * v') := by
    have a : u' ^ 2 + K ≤ (1 + K) * v' ^ 2 := by
      nlinarith only [hv', hK, mul_nonneg hK (sq_nonneg u')]
    have b : v' ^ 2 ≤ (1 + 2 * n) * (v * v') := by
      have := mul_le_mul_of_nonneg_right hv'v hv'0
      linarith
    have := mul_le_mul_of_nonneg_left b (by linarith : (0 : ℝ) ≤ 1 + K)
    linarith
  -- the splitting `Ξ = d (x⁴ - z⁴) + (u'² + K)(x⁴ - y⁴)`
  have hsplit : (u ^ 2 + K) * (x ^ 4 - z ^ 4) - (u' ^ 2 + K) * (y ^ 4 - z ^ 4)
      = (u ^ 2 - u' ^ 2) * (x ^ 4 - z ^ 4) + (u' ^ 2 + K) * (x ^ 4 - y ^ 4) := by ring
  set c₁ := 15 * (2 + 2 * n) with hc₁
  set c₂ := 4 * ((1 + K) * (1 + 2 * n)) with hc₂
  have hstar : |(u ^ 2 + K) * (x ^ 4 - z ^ 4) - (u' ^ 2 + K) * (y ^ 4 - z ^ 4)|
      ≤ c₁ * (v * (Q * x ^ 3 * y)) + c₂ * (v * v' * (x ^ 3 * z)) := by
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ u' ^ 2 + K)]
    have a1 := mul_le_mul hdv E1 (abs_nonneg _) (by positivity)
    have a2 := mul_le_mul hKv E2 (abs_nonneg _) (by positivity)
    calc _ ≤ Q * ((2 + 2 * n) * v) * (15 * (x ^ 3 * y))
          + (1 + K) * (1 + 2 * n) * (v * v') * (4 * (x ^ 3 * z)) := add_le_add a1 a2
      _ = _ := by rw [hc₁, hc₂]; ring
  set C₀ := 60 * (n + 1) ^ 2 * (1 + K) with hC₀
  have hcc : c₁ * (2 * n) + c₂ * 2 ≤ C₀ := by
    rw [hc₁, hc₂, hC₀]
    nlinarith only [hn0, hK, mul_nonneg hK hn0, mul_nonneg (mul_nonneg hK hn0) hn0]
  have hC0 : 0 ≤ C₀ := by positivity
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hc₂0 : 0 ≤ c₂ := by positivity
  set P := v * v' * (1 + x ^ 2) * (1 + y ^ 2) with hP
  have hP0 : 0 ≤ P := by positivity
  have hvv : 0 ≤ v * v' := by positivity
  rcases le_total Q Y with hQY | hYQ
  · -- `|q| ≤ |P - q|`: the term `1`
    have F5 : x ≤ 2 * y := rg_min_le_mul (by norm_num) hM (by linarith)
    have F6 : z ≤ y := min_le_min_right M hQY
    have hQv : Q ≤ n * v' := hQY.trans (hYu.trans (mul_le_mul_of_nonneg_left hu'_v' hn0))
    have b1 : v * (Q * x ^ 3 * y) ≤ (2 * n) * (v * v' * (x ^ 2 * y ^ 2)) := by
      have h1 := mul_le_mul hQv F5 hx (by positivity)
      calc v * (Q * x ^ 3 * y) = v * ((Q * x) * (x ^ 2 * y)) := by ring
        _ ≤ v * ((n * v' * (2 * y)) * (x ^ 2 * y)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by positivity)) hv0
        _ = _ := by ring
    have b2 : v * v' * (x ^ 3 * z) ≤ 2 * (v * v' * (x ^ 2 * y ^ 2)) := by
      have h1 := mul_le_mul F5 F6 hz (by positivity)
      calc v * v' * (x ^ 3 * z) = v * v' * (x ^ 2 * (x * z)) := by ring
        _ ≤ v * v' * (x ^ 2 * (2 * y * y)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) hvv
        _ = _ := by ring
    have hxy : v * v' * (x ^ 2 * y ^ 2) ≤ P := by
      rw [hP]
      have : x ^ 2 * y ^ 2 ≤ (1 + x ^ 2) * (1 + y ^ 2) := by
        nlinarith only [sq_nonneg x, sq_nonneg y]
      calc v * v' * (x ^ 2 * y ^ 2) ≤ v * v' * ((1 + x ^ 2) * (1 + y ^ 2)) :=
            mul_le_mul_of_nonneg_left this hvv
        _ = _ := by ring
    have hfin : |(u ^ 2 + K) * (x ^ 4 - z ^ 4) - (u' ^ 2 + K) * (y ^ 4 - z ^ 4)| ≤ C₀ * P := by
      have e1 := mul_le_mul_of_nonneg_left b1 hc₁0
      have e2 := mul_le_mul_of_nonneg_left b2 hc₂0
      have hW0 : 0 ≤ v * v' * (x ^ 2 * y ^ 2) := by positivity
      calc _ ≤ c₁ * (v * (Q * x ^ 3 * y)) + c₂ * (v * v' * (x ^ 3 * z)) := hstar
        _ ≤ (c₁ * (2 * n) + c₂ * 2) * (v * v' * (x ^ 2 * y ^ 2)) := by nlinarith only [e1, e2]
        _ ≤ C₀ * P := mul_le_mul hcc hxy hW0 hC0
    calc _ ≤ C₀ * P * (1 + Y ^ 2) := mul_le_mul_of_nonneg_right hfin (by positivity)
      _ ≤ C₀ * P * ((1 + Y ^ 2) + (1 + Q ^ 2)) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg Q]) (by positivity)
  · -- `|q| > |P - q|`: the term `⟨q⟩²/⟨P - q⟩²`
    have F7 : x ≤ 2 * z := rg_min_le_mul (by norm_num) hM (by linarith)
    have F8 := rg_trunc_swap hY hM hYQ
    set A := (1 + Q ^ 2) * (1 + y ^ 2) with hA
    have hA0 : 0 ≤ A := by positivity
    have hY0 : 0 ≤ 1 + Y ^ 2 := by positivity
    have hx2 : x ^ 2 * (1 + Y ^ 2) ≤ 4 * A := by
      have h1 : x ^ 2 ≤ 4 * z ^ 2 := by
        have := pow_le_pow_left₀ hx F7 2; nlinarith only [this]
      have := mul_le_mul_of_nonneg_right h1 hY0
      nlinarith only [this, F8]
    have h1Y : 1 + Y ^ 2 ≤ n ^ 2 * v' ^ 2 := by
      have h1 := pow_le_pow_left₀ hY hYu 2
      rw [hv']
      nlinarith only [h1, hn, sq_nonneg u', mul_nonneg (sq_nonneg n) (sq_nonneg u')]
    have hQy : Q ^ 2 * y ^ 2 ≤ A := by
      rw [hA]; nlinarith only [sq_nonneg Q, sq_nonneg y]
    have c1 : Q * x * y * (1 + Y ^ 2) ≤ (2 * n) * (A * v') := by
      refine rg_le_of_sq_le_sq (by positivity) (by positivity) ?_
      have e : (Q * x * y * (1 + Y ^ 2)) ^ 2
          = (x ^ 2 * (1 + Y ^ 2)) * ((Q ^ 2 * y ^ 2) * (1 + Y ^ 2)) := by ring
      rw [e]
      have k1 := mul_le_mul hx2 (mul_le_mul hQy h1Y hY0 hA0) (by positivity) (by positivity)
      calc _ ≤ 4 * A * (A * (n ^ 2 * v' ^ 2)) := k1
        _ = _ := by ring
    have c2 : x * z * (1 + Y ^ 2) ≤ 2 * A := by
      refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
      have e : (x * z * (1 + Y ^ 2)) ^ 2 = (x ^ 2 * (1 + Y ^ 2)) * (z ^ 2 * (1 + Y ^ 2)) := by
        ring
      rw [e]
      have := mul_le_mul hx2 F8 (by positivity) (by positivity)
      calc _ ≤ 4 * A * A := this
        _ = _ := by ring
    have d1 : v * (Q * x ^ 3 * y) * (1 + Y ^ 2) ≤ (2 * n) * (v * v' * x ^ 2 * A) := by
      have := mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ v * x ^ 2)
      calc v * (Q * x ^ 3 * y) * (1 + Y ^ 2) = v * x ^ 2 * (Q * x * y * (1 + Y ^ 2)) := by ring
        _ ≤ v * x ^ 2 * ((2 * n) * (A * v')) := this
        _ = _ := by ring
    have d2 : v * v' * (x ^ 3 * z) * (1 + Y ^ 2) ≤ 2 * (v * v' * x ^ 2 * A) := by
      have := mul_le_mul_of_nonneg_left c2 (by positivity : 0 ≤ v * v' * x ^ 2)
      calc v * v' * (x ^ 3 * z) * (1 + Y ^ 2) = v * v' * x ^ 2 * (x * z * (1 + Y ^ 2)) := by
            ring
        _ ≤ v * v' * x ^ 2 * (2 * A) := this
        _ = _ := by ring
    have hxA : v * v' * x ^ 2 * A ≤ P * (1 + Q ^ 2) := by
      rw [hP, hA]
      have h1 : x ^ 2 ≤ 1 + x ^ 2 := by linarith
      have := mul_le_mul_of_nonneg_left h1 hvv
      have hB : 0 ≤ (1 + Q ^ 2) * (1 + y ^ 2) := by positivity
      calc v * v' * x ^ 2 * ((1 + Q ^ 2) * (1 + y ^ 2))
          ≤ v * v' * (1 + x ^ 2) * ((1 + Q ^ 2) * (1 + y ^ 2)) :=
            mul_le_mul_of_nonneg_right this hB
        _ = _ := by ring
    have hW0 : 0 ≤ v * v' * x ^ 2 * A := by positivity
    have hfin : |(u ^ 2 + K) * (x ^ 4 - z ^ 4) - (u' ^ 2 + K) * (y ^ 4 - z ^ 4)| * (1 + Y ^ 2)
        ≤ C₀ * (P * (1 + Q ^ 2)) := by
      have h1 := mul_le_mul_of_nonneg_right hstar hY0
      have e1 := mul_le_mul_of_nonneg_left d1 hc₁0
      have e2 := mul_le_mul_of_nonneg_left d2 hc₂0
      calc _ ≤ (c₁ * (v * (Q * x ^ 3 * y)) + c₂ * (v * v' * (x ^ 3 * z))) * (1 + Y ^ 2) := h1
        _ ≤ (c₁ * (2 * n) + c₂ * 2) * (v * v' * x ^ 2 * A) := by nlinarith only [e1, e2]
        _ ≤ C₀ * (P * (1 + Q ^ 2)) := mul_le_mul hcc hxA hW0 hC0
    calc _ ≤ C₀ * (P * (1 + Q ^ 2)) := hfin
      _ ≤ C₀ * P * ((1 + Y ^ 2) + (1 + Q ^ 2)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg Y]) (by positivity)

/-- **(3.14) for real numbers**, both cases: with `R = 1 + (1 + Q²)/(1 + X²) + (1 + Q²)/(1 + Y²)`,
`|Ξ| ≤ C v v' (1 + x²)(1 + y²) R`. -/
theorem rg_xi_real {u u' X Y Q M n K v v' : ℝ} (hu : 0 ≤ u) (hu' : 0 ≤ u') (hX : 0 ≤ X)
    (hY : 0 ≤ Y) (hQ : 0 ≤ Q) (hM : 0 ≤ M) (hn : 1 ≤ n) (hK : 0 ≤ K)
    (hv : v ^ 2 = 1 + u ^ 2) (hv0 : 0 ≤ v) (hv' : v' ^ 2 = 1 + u' ^ 2) (hv'0 : 0 ≤ v')
    (hXY : |X - Y| ≤ Q) (hQXY : Q ≤ X + Y) (hXu : X ≤ n * u) (hYu : Y ≤ n * u')
    (hd : |u ^ 2 - u' ^ 2| ≤ Q * (u + u')) (hu'Q : u' ≤ u + Q) (huQ : u ≤ u' + Q) :
    |(u ^ 2 + K) * (min X M ^ 4 - min Q M ^ 4) - (u' ^ 2 + K) * (min Y M ^ 4 - min Q M ^ 4)|
      ≤ (60 * (n + 1) ^ 2 * (1 + K)) * (v * v' * (1 + min X M ^ 2) * (1 + min Y M ^ 2))
        * (1 + (1 + Q ^ 2) / (1 + X ^ 2) + (1 + Q ^ 2) / (1 + Y ^ 2)) := by
  set C₀ := 60 * (n + 1) ^ 2 * (1 + K)
  have hC0 : 0 ≤ C₀ := by positivity
  have hX1 : 0 < 1 + X ^ 2 := by positivity
  have hY1 : 0 < 1 + Y ^ 2 := by positivity
  have hq1 : 0 ≤ (1 + Q ^ 2) / (1 + X ^ 2) := by positivity
  have hq2 : 0 ≤ (1 + Q ^ 2) / (1 + Y ^ 2) := by positivity
  rcases le_total Y X with hYX | hXY'
  · have h := rg_xi_core (K := K) (M := M) hu' hX hY hQ hM hn hK hv hv0 hv' hv'0 hXY hQXY hXu
      hYu hd hu'Q hYX
    have e : (1 + Y ^ 2 + (1 + Q ^ 2)) = (1 + (1 + Q ^ 2) / (1 + Y ^ 2)) * (1 + Y ^ 2) := by
      field_simp
    rw [e, ← mul_assoc] at h
    have h' := le_of_mul_le_mul_right h hY1
    refine h'.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  · have hXY2 : |Y - X| ≤ Q := by rwa [abs_sub_comm]
    have hd2 : |u' ^ 2 - u ^ 2| ≤ Q * (u' + u) := by rwa [abs_sub_comm, add_comm u']
    have h := rg_xi_core (K := K) (M := M) hu hY hX hQ hM hn hK hv' hv'0 hv hv0 hXY2
      (by linarith) hYu hXu hd2 huQ hXY'
    have e : (1 + X ^ 2 + (1 + Q ^ 2)) = (1 + (1 + Q ^ 2) / (1 + X ^ 2)) * (1 + X ^ 2) := by
      field_simp
    rw [e, ← mul_assoc] at h
    have h' := le_of_mul_le_mul_right h hX1
    have e2 : |(u' ^ 2 + K) * (min Y M ^ 4 - min Q M ^ 4)
          - (u ^ 2 + K) * (min X M ^ 4 - min Q M ^ 4)|
        = |(u ^ 2 + K) * (min X M ^ 4 - min Q M ^ 4) - (u' ^ 2 + K) * (min Y M ^ 4 - min Q M ^ 4)|
      := abs_sub_comm _ _
    rw [e2] at h'
    refine h'.trans ?_
    have e3 : v' * v * (1 + min Y M ^ 2) * (1 + min X M ^ 2)
        = v * v' * (1 + min X M ^ 2) * (1 + min Y M ^ 2) := by ring
    rw [e3]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end

section

open Filter Set Topology

/-- `‖a - b - 2c‖² ≤ 2‖a - b‖² + 8‖c‖²`. -/
theorem vc_norm_sq_le (a b c : ℂ) :
    ‖a - b - 2 * c‖ ^ 2 ≤ 2 * ‖a - b‖ ^ 2 + 8 * ‖c‖ ^ 2 := by
  have h := norm_sub_sq_le (a - b) (2 * c)
  rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at h
  nlinarith

/-- `‖(x - x') + (y' - y) + (z - z')‖² ≤ 4‖x - x'‖² + 4‖y - y'‖² + 2‖z - z'‖²`. -/
theorem vc_norm_sq_le3 (x y z : ℂ) : ‖x + y + z‖ ^ 2 ≤ 4 * ‖x‖ ^ 2 + 4 * ‖y‖ ^ 2 + 2 * ‖z‖ ^ 2 := by
  have h1 := norm_add_sq_le (x + y) z
  have h2 := norm_add_sq_le x y
  nlinarith

end

section

open Complex Filter Set Topology
open scoped ComplexConjugate

theorem nx_norm_F_sq_le (a b q : ℂ) :
    ‖(-a - b + q) / 2‖ ^ 2 ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖q‖ ^ 2 := by
  have h := vc_norm_sq_le3 (-a) (-b) q
  rw [norm_neg, norm_neg, ← sub_eq_add_neg] at h
  rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, div_pow]
  nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖, sq_nonneg ‖q‖]

end

section

open Filter Set Topology Complex
open scoped ComplexConjugate

/-- `x² ≤ C x L` with `x, C, L ≥ 0` gives `x ≤ C L`. -/
theorem vo_le_of_sq_le {x C L : ℝ} (hx : 0 ≤ x) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (h : x ^ 2 ≤ C * x * L) : x ≤ C * L := by
  rcases hx.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · nlinarith

end

section

open Complex Filter Set Topology
open scoped ComplexConjugate

/-- The cutoff radius `M_n = √((N + 4) n)` of the regularization `b_M(𝒫)` used with `S_n`. -/
noncomputable def nxM (N n : ℕ) : ℝ := √((N + 4) * n)

theorem nxM_sq (N n : ℕ) : nxM N n ^ 2 = (N + 4) * n := Real.sq_sqrt (by positivity)

theorem nxM_nonneg (N n : ℕ) : 0 ≤ nxM N n := Real.sqrt_nonneg _

end

open Filter Topology

/-- For `f ≥ 0`: `f² → 0` iff `f → 0`. -/
theorem tendsto_sq_zero_iff {α : Type*} {l : Filter α} {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    Tendsto (fun a => f a ^ 2) l (𝓝 0) ↔ Tendsto f l (𝓝 0) := by
  constructor
  · intro h
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h
    simp only [Function.comp_def, Real.sqrt_sq (hf _), Real.sqrt_zero] at h2
    exact h2
  · intro h
    simpa using h.pow 2

end DFT.Continuum.Torus.TDDFT
