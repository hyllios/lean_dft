/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import ForMathlib.Analysis.Fourier.PlancherelIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Low-frequency exclusion and the kinetic layer bound

## Main results

* `Pauli.low_bound` bounds the low-frequency amplitude by the volume of the ball.
* `Pauli.layer` controls the large values of the density at each kinetic threshold.
-/

namespace QM.ManyBody.LiebThirring
open MeasureTheory FourierTransform Filter Set
open scoped ENNReal Real RealInnerProductSpace
noncomputable section

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

abbrev Field (E H : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup H] := Lp H 2 (volume : Measure E)

/-- Scalar one-body tests have occupation at most their squared norm. -/
def Pauli (F : Field E H) := ∀ f : E → ℂ, MemLp f 2 volume →
  ‖∫ ξ, f ξ • F ξ‖ ^ 2 ≤ ∫ ξ, ‖f ξ‖ ^ 2

def rho (F : Field E H) (x : E) := ‖(𝓕 F : Field E H) x‖ ^ 2

def low (F : Field E H) (R : ℝ) : Field E H :=
  ((Lp.memLp F).indicator
    (Metric.isClosed_closedBall (x := (0 : E)) (ε := R)).measurableSet.nullMeasurableSet
    |>.toLp _)

variable {F : Field E H}

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
lemma low_ae (F : Field E H) (R : ℝ) :
    ⇑(low F R) =ᵐ[volume] (Metric.closedBall 0 R).indicator (⇑F) :=
  MemLp.coeFn_toLp _

theorem Pauli.low_bound (h : Pauli F) (R : ℝ) :
    ∀ᵐ x ∂volume, rho (low F R) x ≤ volume.real (Metric.closedBall (0 : E) R) := by
  let B := Metric.closedBall (0 : E) R
  have hc : IsCompact B := isCompact_closedBall _ _
  have hi := ((Lp.memLp F).locallyIntegrable (by norm_num)).integrableOn_isCompact hc
  have hl := ((integrable_indicator_iff hc.measurableSet).mpr hi).congr (low_ae F R).symm
  filter_upwards [Lp.fourier_ae_eq_integral (low F R) hl] with x hx
  let e (ξ : E) : ℂ := (Real.fourierChar (-⟪ξ, x⟫) : ℂ)
  have he : Continuous e := by
    exact (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg).subtype_val
  have hn (ξ : E) : ‖B.indicator e ξ‖ = B.indicator (1 : E → ℝ) ξ := by
    by_cases hξ : ξ ∈ B <;> simp [hξ, e]
  have hm : MemLp (B.indicator e) 2 volume := by
    apply (memLp_indicator_const 2 hc.measurableSet.nullMeasurableSet (1 : ℝ)
      (Or.inr hc.measure_lt_top.ne)).mono' (he.aestronglyMeasurable.indicator hc.measurableSet)
    exact ae_of_all _ fun ξ => (hn ξ).le
  have hsum : (∫ ξ, ‖B.indicator e ξ‖ ^ 2) = volume.real B := by
    rw [← integral_indicator_one hc.measurableSet]
    apply integral_congr_ae
    exact ae_of_all _ fun ξ => by dsimp only; rw [hn]; by_cases hξ : ξ ∈ B <;> simp [hξ]
  unfold rho
  rw [hx, Real.fourier_eq]
  have heq : (∫ ξ, Real.fourierChar (-⟪ξ, x⟫) • low F R ξ) =
      ∫ ξ, B.indicator e ξ • F ξ := by
    apply integral_congr_ae
    filter_upwards [low_ae F R] with ξ hξ
    rw [hξ, Circle.smul_def]
    by_cases hh : ξ ∈ B <;> simp [show Metric.closedBall (0 : E) R = B from rfl, hh, e]
  rw [heq]
  exact (h _ hm).trans_eq hsum

def unitVolume (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :=
  volume.real (Metric.ball (0 : E) 1)

lemma volume_pos : 0 < unitVolume E := by
  rw [unitVolume, Measure.real_def]
  exact ENNReal.toReal_pos (Metric.measure_ball_pos _ _ (by norm_num)).ne'
    measure_ball_lt_top.ne

def exponent (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  2 / (Module.finrank ℝ E : ℝ)

def level (F : Field E H) (x : E) :=
  (rho F x / (4 * unitVolume E)) ^ exponent E

lemma level_bound (hd : 0 < Module.finrank ℝ E) {x : E} {t : ℝ} (ht : 0 < t)
    (hx : t < level F x) : volume.real (Metric.closedBall (0 : E) (Real.sqrt t)) ≤ rho F x / 4 := by
  have hd' : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hd
  have hv := volume_pos (E := E)
  have hn : 0 ≤ rho F x := sq_nonneg _
  rw [Measure.addHaar_real_closedBall _ _ (Real.sqrt_nonneg t), Real.sqrt_eq_rpow,
    ← Real.rpow_mul_natCast ht.le]
  have h := Real.rpow_le_rpow ht.le hx.le (show 0 ≤ 1 / 2 * (Module.finrank ℝ E : ℝ)
    by positivity)
  unfold level exponent at h
  rw [← Real.rpow_mul (by positivity), show (2 / (Module.finrank ℝ E : ℝ)) *
    (1 / 2 * Module.finrank ℝ E) = 1 by field_simp, Real.rpow_one] at h
  unfold unitVolume at *
  refine (mul_le_mul_of_nonneg_right h hv.le).trans_eq ?_
  field_simp

omit [CompleteSpace H] in
lemma square_integral (u : Field E H) : (∫ x, ‖u x‖ ^ 2) = ‖u‖ ^ 2 := by
  have he := L2.inner_def (𝕜 := ℂ) u u
  simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, integral_ofReal] at he
  exact (Complex.ofReal_injective he).symm

def strip (a b t : ℝ) := if t ∈ Ioo (0 : ℝ) a then b else 0

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private lemma half_bound {a b : H} (h : ‖b‖ ^ 2 ≤ ‖a‖ ^ 2 / 4) :
    ‖a‖ ^ 2 / 4 ≤ ‖a - b‖ ^ 2 := by
  have hb : ‖b‖ ≤ ‖a‖ / 2 :=
    le_of_sq_le_sq (by linarith) (by positivity)
  have hn := norm_sub_norm_le a b
  nlinarith [norm_nonneg a]

theorem Pauli.layer (h : Pauli F) (hd : 0 < Module.finrank ℝ E) (t : ℝ) :
    (∫ x, strip (level F x) (rho F x / 4) t) ≤
      ∫ ξ, strip (‖ξ‖ ^ 2) (‖F ξ‖ ^ 2) t := by
  by_cases ht : 0 < t
  swap
  · simp [strip, ht]
  let R := Real.sqrt t
  let G := F - low F R
  have ha : ∀ᵐ x ∂volume, strip (level F x) (rho F x / 4) t ≤ rho G x := by
    filter_upwards [h.low_bound R, Lp.coeFn_sub (𝓕 F) (𝓕 (low F R))] with x hx he
    unfold strip
    split_ifs with hh
    · have hp := hx.trans (level_bound hd ht hh.2)
      unfold rho G
      rw [fourier_sub, he]
      exact half_bound hp
    exact sq_nonneg _
  have hb : (fun ξ => ‖G ξ‖ ^ 2) =ᵐ[volume] fun ξ => strip (‖ξ‖ ^ 2) (‖F ξ‖ ^ 2) t := by
    filter_upwards [Lp.coeFn_sub F (low F R), low_ae F R] with ξ hξ he
    have hh : ξ ∈ Metric.closedBall (0 : E) R ↔ ‖ξ‖ ^ 2 ≤ t := by
      simp [Metric.mem_closedBall, R, Real.le_sqrt (norm_nonneg ξ) ht.le]
    simp only [G, hξ, Pi.sub_apply, he, strip, Set.mem_Ioo, ht, true_and]
    by_cases hn : ‖ξ‖ ^ 2 ≤ t
    · simp [hh.mpr hn, not_lt.mpr hn]
    simp [mt hh.mp hn, lt_of_not_ge hn]
  rw [← integral_congr_ae hb, square_integral, ← Lp.norm_fourier_eq G, ← square_integral]
  apply integral_mono_of_nonneg _ (Lp.memLp (𝓕 G)).norm.integrable_sq ha
  exact ae_of_all _ fun x => by dsimp only [Pi.zero_apply, strip, rho]; split <;> positivity

end
end QM.ManyBody.LiebThirring
