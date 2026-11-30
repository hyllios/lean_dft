/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import ForMathlib.Analysis.Fourier.TorusPrimitive

/-!
# Translations of scalar fields on the unit circle

Translation acts by a unit complex phase on each Fourier coefficient and preserves every Sobolev norm.
-/

namespace DFT.Continuum.Torus.TDDFT.RingCurrent

open Complex

/-- The multiplier for translating a Fourier mode by a real displacement. -/
noncomputable def translationPhase (b : ℝ) (k : Mom 1) : ℂ :=
  exp ((b * kComp k 0 : ℝ) * I)

theorem phase_add (b : ℝ) (k l : Mom 1) :
    translationPhase b (k + l) = translationPhase b k * translationPhase b l := by
  rw [translationPhase, translationPhase, translationPhase, ← exp_add]
  congr 1
  simp only [kComp, Pi.add_apply, Int.cast_add]
  push_cast
  ring

theorem norm_phase (b : ℝ) (k : Mom 1) : ‖translationPhase b k‖ = 1 :=
  norm_exp_ofReal_mul_I _

/-- Translation acting on a one-body field. -/
noncomputable def translateField (b : ℝ) (f : Fn 1) : Fn 1 := fun k => translationPhase b k * f k

theorem translateField_sobolev (s : ℕ) (b : ℝ) (f : Fn 1) :
    (MemHs s (translateField b f) ↔ MemHs s f) ∧
    normHsSq s (translateField b f) = normHsSq s f := by
  have unit (k : Mom 1) : ‖translationPhase b k‖ = 1 := norm_exp_ofReal_mul_I _
  simp [MemHs, normHsSq, translateField, unit]

theorem dx_translate (s : ℝ) (f : Fn 1) : dx (translateField s f) = translateField s (dx f) := by
  funext k
  simp only [dx, translateField]
  ring

theorem dx_sub (f g : Fn 1) : dx (f-g) = dx f - dx g := by
  funext k
  simp only [dx, Pi.sub_apply, mul_sub]

theorem translate_sub (s : ℝ) (f g : Fn 1) :
    translateField s (f-g) = translateField s f - translateField s g := by
  funext k
  simp only [translateField, Pi.sub_apply, mul_sub]

private theorem phase_displacement (s t : ℝ) (k : Mom 1) :
    ‖translationPhase s k - translationPhase t k‖ ≤ |s-t| * |kComp k 0| := by
  have e : translationPhase s k = translationPhase t k *
      exp (I * (((s-t) * kComp k 0 : ℝ) : ℂ)) := by
    unfold translationPhase
    rw [← exp_add]
    congr 1
    push_cast
    ring
  rw [e, ← mul_sub_one, norm_mul, show ‖translationPhase t k‖ = 1 from norm_exp_ofReal_mul_I _,
    one_mul, ← abs_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- Translation is Lipschitz in L² for an H¹ field. -/
theorem translateField_L2_displacement (s t : ℝ) {f : Fn 1} (hf : MemHs 1 f) :
    normL2Sq (translateField s f - translateField t f) ≤ (s-t)^2 * normHsSq 1 f := by
  have hs := ((translateField_sobolev 1 s f).1.mpr hf).memL2
  have ht := ((translateField_sobolev 1 t f).1.mpr hf).memL2
  have p (k : Mom 1) : ‖(translateField s f - translateField t f) k‖^2 ≤
      (s-t)^2 * ((1+kSq k^1) * ‖f k‖^2) := by
    simp only [Pi.sub_apply, translateField, ← sub_mul, norm_mul, mul_pow, pow_one]
    have h := pow_le_pow_left₀ (norm_nonneg _) (phase_displacement s t k) 2
    rw [mul_pow, sq_abs, sq_abs] at h
    have h' := h.trans (mul_le_mul_of_nonneg_left ((ke_kComp_sq_le k 0).trans
      (le_add_of_nonneg_left zero_le_one)) (sq_nonneg _))
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h' (sq_nonneg ‖f k‖)
  simpa only [tsum_mul_left, normL2Sq, normHsSq] using
    (qb_memL2_sub hs ht).tsum_le_tsum p (hf.mul_left ((s-t)^2))

/-- Translation is Lipschitz in the Fourier ℓ¹ norm for an H⁴ field. -/
theorem translateField_l1_displacement (s t : ℝ) {n : Fn 1} (hn : MemHs 4 n) :
    (∑' k, ‖(translateField s n - translateField t n) k‖) ≤
      |s-t| * ∑' k, (1+kSq k) * ‖n k‖ := by
  obtain ⟨_, _, wt⟩ := ke_l1_le_H4 (D := 1) (by decide)
  have hw := (wt n hn).1.mul_left |s-t|
  have p (k : Mom 1) : ‖(translateField s n - translateField t n) k‖ ≤
      |s-t| * ((1+kSq k) * ‖n k‖) := by
    simp only [Pi.sub_apply, translateField, ← sub_mul, norm_mul]
    have h := (phase_displacement s t k).trans (mul_le_mul_of_nonneg_left
      (ke_abs_kComp_le k 0) (abs_nonneg _))
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h (norm_nonneg (n k))
  simpa only [tsum_mul_left] using
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) p hw).tsum_le_tsum p hw

theorem translateField_real (b : ℝ) {f : Fn 1} (hf : IsReal f) : IsReal (translateField b f) := by
  intro k
  simp [translateField, translationPhase, kComp, hf k, ← Complex.exp_conj, mul_assoc, map_ofNat]

theorem pointValue_translate (b : ℝ) (n : Fn 1) (x : Fin 1 → ℝ) :
    pointValue (translateField b n) x = pointValue n (fun i => x i + b) := by
  unfold pointValue
  apply tsum_congr
  intro k
  simp only [translateField, translationPhase, Fin.sum_univ_one]
  rw [mul_comm (exp _ ) (n k), mul_assoc, ← exp_add]
  congr 2
  simp only [kComp]
  push_cast
  ring

end DFT.Continuum.Torus.TDDFT.RingCurrent
