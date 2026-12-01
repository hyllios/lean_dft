/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Group.Prod

/-!
# Young's convolution inequality

For `1 ≤ p, q` and `0 < r < ∞` with `1/p + 1/q = 1 + 1/r`,
`‖f ⋆ g‖_r ≤ ‖L‖ ‖f‖_p ‖g‖_q`.

The proof is the classical one. Write `a(y) b(x - y)` as a product of three powers with exponents
`1/r`, `1/p - 1/r`, `1/q - 1/r` (which sum to `1`), apply the three-factor Hölder inequality
`lintegral_prod_norm_pow_le`, raise to the power `r` and use Tonelli and translation invariance.
Mathlib has the conjugate endpoint `r = ∞` (`MeasureTheory.eNorm_convolution_le`).

## Main results

* `ForMathlib.lintegral_conv_rpow_le`: the inequality for `ℝ≥0∞`-valued functions,
  `∫⁻ (∫⁻ a(y) b(x - y) dy)^r dx ≤ (∫⁻ a^p)^{r/p} (∫⁻ b^q)^{r/q}`.
* `ForMathlib.eLpNorm_convolution_le_young`, `ForMathlib.memLp_convolution_young`:
  **Young's convolution inequality** with real exponents.
-/

namespace ForMathlib

open MeasureTheory ENNReal
open scoped Convolution

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
  {μ : Measure G} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

/-- The three-factor splitting `a b = (a^p b^q)^{1/r} (a^p)^{1/p - 1/r} (b^q)^{1/q - 1/r}`. -/
lemma mul_eq_split (a b : ℝ≥0∞) {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpr : 0 ≤ 1 / p - 1 / r) (hqr : 0 ≤ 1 / q - 1 / r) :
    a * b = (a ^ p * b ^ q) ^ (1 / r) * (a ^ p) ^ (1 / p - 1 / r) * (b ^ q) ^ (1 / q - 1 / r) := by
  rw [mul_rpow_of_nonneg _ _ (by positivity), ← rpow_mul, ← rpow_mul, ← rpow_mul, ← rpow_mul]
  have ha : a = a ^ (p * (1 / r)) * a ^ (p * (1 / p - 1 / r)) := by
    rw [← rpow_add_of_nonneg _ _ (by positivity) (mul_nonneg hp.le hpr)]
    rw [show p * (1 / r) + p * (1 / p - 1 / r) = 1 by field_simp; ring, rpow_one]
  have hb : b = b ^ (q * (1 / r)) * b ^ (q * (1 / q - 1 / r)) := by
    rw [← rpow_add_of_nonneg _ _ (by positivity) (mul_nonneg hq.le hqr)]
    rw [show q * (1 / r) + q * (1 / q - 1 / r) = 1 by field_simp; ring, rpow_one]
  conv_lhs => rw [ha, hb]
  ring

/-- **Young's inequality for `ℝ≥0∞`-valued functions**: for `1 ≤ p, q`, `0 < r` with
`1/p + 1/q = 1 + 1/r`,
`∫⁻ (∫⁻ a(y) b(x - y) dy)^r dx ≤ (∫⁻ a^p)^{r/p} (∫⁻ b^q)^{r/q}`. -/
theorem lintegral_conv_rpow_le {a b : G → ℝ≥0∞} (ha : AEMeasurable a μ) (hb : AEMeasurable b μ)
    {p q r : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 0 < r) (hpqr : 1 / p + 1 / q = 1 + 1 / r) :
    ∫⁻ x, (∫⁻ y, a y * b (x - y) ∂μ) ^ r ∂μ ≤
      (∫⁻ y, a y ^ p ∂μ) ^ (r / p) * (∫⁻ y, b y ^ q ∂μ) ^ (r / q) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hpr : 0 ≤ 1 / p - 1 / r := by
    have : 1 / q ≤ 1 := by rw [div_le_one hq0]; exact hq
    linarith
  have hqr : 0 ≤ 1 / q - 1 / r := by
    have : 1 / p ≤ 1 := by rw [div_le_one hp0]; exact hp
    linarith
  set A := ∫⁻ y, a y ^ p ∂μ
  set B := ∫⁻ y, b y ^ q ∂μ
  -- translation invariance
  have hB : ∀ x, ∫⁻ y, b (x - y) ^ q ∂μ = B := fun x =>
    lintegral_sub_left_eq_self (fun y => b y ^ q) x
  have hbx : ∀ x, AEMeasurable (fun y => b (x - y)) μ := fun x =>
    hb.comp_quasiMeasurePreserving (μ.measurePreserving_sub_left x).quasiMeasurePreserving
  -- pointwise Hölder
  have hpt : ∀ x, (∫⁻ y, a y * b (x - y) ∂μ) ^ r ≤
      (∫⁻ y, a y ^ p * b (x - y) ^ q ∂μ) *
        (A ^ (r * (1 / p - 1 / r)) * B ^ (r * (1 / q - 1 / r))) := by
    intro x
    have hsplit : ∀ y, a y * b (x - y) = ∏ i : Fin 3,
        (![fun y => a y ^ p * b (x - y) ^ q, fun y => a y ^ p, fun y => b (x - y) ^ q] i y) ^
          (![1 / r, 1 / p - 1 / r, 1 / q - 1 / r] i) := fun y => by
      rw [Fin.prod_univ_three]
      exact mul_eq_split _ _ hp0 hq0 hr hpr hqr
    have hH := lintegral_prod_norm_pow_le (μ := μ) (Finset.univ : Finset (Fin 3))
      (f := ![fun y => a y ^ p * b (x - y) ^ q, fun y => a y ^ p, fun y => b (x - y) ^ q])
      (p := ![1 / r, 1 / p - 1 / r, 1 / q - 1 / r])
      (fun i _ => by
        fin_cases i
        · exact (ha.pow_const p).mul ((hbx x).pow_const q)
        · exact ha.pow_const p
        · exact (hbx x).pow_const q)
      (by
        rw [Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        linarith)
      (fun i _ => by
        fin_cases i
        · exact (by positivity : (0 : ℝ) ≤ 1 / r)
        · exact hpr
        · exact hqr)
    simp_rw [← hsplit] at hH
    rw [Fin.prod_univ_three] at hH
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hH
    rw [hB x] at hH
    calc (∫⁻ y, a y * b (x - y) ∂μ) ^ r
        ≤ ((∫⁻ y, a y ^ p * b (x - y) ^ q ∂μ) ^ (1 / r) * A ^ (1 / p - 1 / r) *
            B ^ (1 / q - 1 / r)) ^ r := rpow_le_rpow hH hr.le
      _ = _ := by
        rw [mul_rpow_of_nonneg _ _ hr.le, mul_rpow_of_nonneg _ _ hr.le, ← rpow_mul, ← rpow_mul,
          ← rpow_mul, show 1 / r * r = 1 by field_simp, rpow_one, mul_comm (1 / p - 1 / r),
          mul_comm (1 / q - 1 / r), mul_assoc]
  -- Tonelli
  have hprod : AEMeasurable (fun z : G × G => a z.2 ^ p * b (z.1 - z.2) ^ q) (μ.prod μ) :=
    ((ha.comp_snd).pow_const p).mul
      ((hb.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant μ μ)).pow_const q)
  have hT : ∫⁻ x, ∫⁻ y, a y ^ p * b (x - y) ^ q ∂μ ∂μ = A * B := by
    rw [lintegral_lintegral_swap hprod]
    have : ∀ y, ∫⁻ x, a y ^ p * b (x - y) ^ q ∂μ = a y ^ p * B := fun y => by
      have hm : AEMeasurable (fun x => b (x - y) ^ q) μ :=
        (hb.comp_quasiMeasurePreserving
          (measurePreserving_sub_right μ y).quasiMeasurePreserving).pow_const q
      rw [lintegral_const_mul'' _ hm, lintegral_sub_right_eq_self (fun x => b x ^ q) y]
    simp_rw [this]
    rw [lintegral_mul_const'' _ (ha.pow_const p)]
  calc ∫⁻ x, (∫⁻ y, a y * b (x - y) ∂μ) ^ r ∂μ
      ≤ ∫⁻ x, (∫⁻ y, a y ^ p * b (x - y) ^ q ∂μ) *
          (A ^ (r * (1 / p - 1 / r)) * B ^ (r * (1 / q - 1 / r))) ∂μ := lintegral_mono hpt
    _ = A * B * (A ^ (r * (1 / p - 1 / r)) * B ^ (r * (1 / q - 1 / r))) := by
        rw [lintegral_mul_const'' _ hprod.lintegral_prod_right', hT]
    _ = A ^ (r / p) * B ^ (r / q) := by
        have e1 : A * A ^ (r * (1 / p - 1 / r)) = A ^ (r / p) := by
          calc A * A ^ (r * (1 / p - 1 / r))
              = A ^ (1 : ℝ) * A ^ (r * (1 / p - 1 / r)) := by rw [rpow_one]
            _ = A ^ (1 + r * (1 / p - 1 / r)) :=
                (rpow_add_of_nonneg _ _ zero_le_one (mul_nonneg hr.le hpr)).symm
            _ = _ := by congr 1; field_simp; ring
        have e2 : B * B ^ (r * (1 / q - 1 / r)) = B ^ (r / q) := by
          calc B * B ^ (r * (1 / q - 1 / r))
              = B ^ (1 : ℝ) * B ^ (r * (1 / q - 1 / r)) := by rw [rpow_one]
            _ = B ^ (1 + r * (1 / q - 1 / r)) :=
                (rpow_add_of_nonneg _ _ zero_le_one (mul_nonneg hr.le hqr)).symm
            _ = _ := by congr 1; field_simp; ring
        rw [← e1, ← e2]; ring

section Convolution

variable {E' E'' F : Type*} [NormedAddCommGroup E'] [NormedAddCommGroup E''] [NormedAddCommGroup F]
  [NormedSpace ℝ E'] [NormedSpace ℝ E''] [NormedSpace ℝ F]
  (L : E' →L[ℝ] E'' →L[ℝ] F)

omit [MeasurableAdd₂ G] [MeasurableNeg G] [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] in
/-- Pointwise bound `‖(f ⋆ g)(x)‖ ≤ ‖L‖ ∫⁻ ‖f(y)‖ ‖g(x - y)‖ dy`. -/
lemma enorm_convolution_le_lintegral (f : G → E') (g : G → E'') (x : G) :
    ‖(f ⋆[L, μ] g) x‖ₑ ≤ ‖L‖ₑ * ∫⁻ y, ‖f y‖ₑ * ‖g (x - y)‖ₑ ∂μ := by
  calc ‖(f ⋆[L, μ] g) x‖ₑ ≤ ∫⁻ y, ‖L (f y) (g (x - y))‖ₑ ∂μ :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ y, ‖L‖ₑ * (‖f y‖ₑ * ‖g (x - y)‖ₑ) ∂μ :=
        lintegral_mono fun y => (L.le_opENorm₂ _ _).trans_eq (mul_assoc _ _ _)
    _ = _ := lintegral_const_mul' _ _ eNorm_ne_top

omit [NormedSpace ℝ E'] [NormedSpace ℝ E''] in
/-- **Young's inequality for a dominated function**: if `‖h x‖ ≤ C ∫⁻ ‖f y‖ ‖g (x - y)‖ dy` almost
everywhere, then `‖h‖_r ≤ C ‖f‖_p ‖g‖_q` for `1 ≤ p, q`, `0 < r` with `1/p + 1/q = 1 + 1/r`. -/
theorem eLpNorm_le_young_of_le {F' : Type*} [NormedAddCommGroup F'] {h : G → F'} {f : G → E'}
    {g : G → E''} (hh : AEStronglyMeasurable h μ) (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) {C : ℝ≥0∞}
    (hb : ∀ᵐ x ∂μ, ‖h x‖ₑ ≤ C * ∫⁻ y, ‖f y‖ₑ * ‖g (x - y)‖ₑ ∂μ) {p q r : ℝ} (hp : 1 ≤ p)
    (hq : 1 ≤ q) (hr : 0 < r) (hpqr : 1 / p + 1 / q = 1 + 1 / r) :
    eLpNorm h (ENNReal.ofReal r) μ ≤
      C * eLpNorm f (ENNReal.ofReal p) μ * eLpNorm g (ENNReal.ofReal q) μ := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hr) ofReal_ne_top hh,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ofReal_ne_top hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hq0) ofReal_ne_top hg,
    toReal_ofReal hr.le, toReal_ofReal hp0.le, toReal_ofReal hq0.le]
  have hY := lintegral_conv_rpow_le (μ := μ) hf.eNorm hg.eNorm hp hq hr hpqr
  calc (∫⁻ x, ‖h x‖ₑ ^ r ∂μ) ^ (1 / r)
      ≤ (∫⁻ x, (C * ∫⁻ y, ‖f y‖ₑ * ‖g (x - y)‖ₑ ∂μ) ^ r ∂μ) ^ (1 / r) := by
        gcongr 1
        refine lintegral_mono_ae (hb.mono fun x hx => ?_)
        gcongr
    _ = C * (∫⁻ x, (∫⁻ y, ‖f y‖ₑ * ‖g (x - y)‖ₑ ∂μ) ^ r ∂μ) ^ (1 / r) := by
        simp_rw [mul_rpow_of_nonneg _ _ hr.le]
        rw [lintegral_const_mul'' _ (by
            exact (AEMeasurable.lintegral_prod_right' (μ := μ) (ν := μ)
              ((hf.eNorm.comp_snd).mul (hg.eNorm.comp_quasiMeasurePreserving
                (quasiMeasurePreserving_sub μ μ)))).pow_const r),
          mul_rpow_of_nonneg _ _ (by positivity), ← rpow_mul, mul_one_div_cancel hr.ne',
          rpow_one]
    _ ≤ C * ((∫⁻ y, ‖f y‖ₑ ^ p ∂μ) ^ (r / p) * (∫⁻ y, ‖g y‖ₑ ^ q ∂μ) ^ (r / q)) ^ (1 / r) := by
        gcongr
    _ = _ := by
        rw [mul_rpow_of_nonneg _ _ (by positivity), ← rpow_mul, ← rpow_mul, mul_assoc]
        congr 3 <;> field_simp

/-- **Young's convolution inequality**: for `1 ≤ p, q`, `0 < r` with `1/p + 1/q = 1 + 1/r`,
`‖f ⋆ g‖_r ≤ ‖L‖ ‖f‖_p ‖g‖_q`. -/
theorem eLpNorm_convolution_le_young {f : G → E'} {g : G → E''} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) {p q r : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 0 < r)
    (hpqr : 1 / p + 1 / q = 1 + 1 / r) :
    eLpNorm (f ⋆[L, μ] g) (ENNReal.ofReal r) μ ≤
      ‖L‖ₑ * eLpNorm f (ENNReal.ofReal p) μ * eLpNorm g (ENNReal.ofReal q) μ :=
  eLpNorm_le_young_of_le (hf.convolution L hg) hf hg
    (Filter.Eventually.of_forall fun x => enorm_convolution_le_lintegral L f g x) hp hq hr hpqr

/-- Young's inequality, membership form. -/
theorem memLp_convolution_young {f : G → E'} {g : G → E''} {p q r : ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal q) μ) (hp : 1 ≤ p)
    (hq : 1 ≤ q) (hr : 0 < r) (hpqr : 1 / p + 1 / q = 1 + 1 / r) :
    MemLp (f ⋆[L, μ] g) (ENNReal.ofReal r) μ := by
  refine (eLpNorm_convolution_le_young L hf.aestronglyMeasurable hg.aestronglyMeasurable hp hq hr
    hpqr).trans_lt ?_
  exact mul_lt_top (mul_lt_top (lt_top_iff_ne_top.mpr eNorm_ne_top) hf.eLpNorm_lt_top)
    hg.eLpNorm_lt_top

end Convolution

end ForMathlib
