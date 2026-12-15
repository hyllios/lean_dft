/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.General.Recovery.Exchange
import DFT.Continuum.General.Recovery.Partition

/-! # Finite approximation with exact marginals -/

open MeasureTheory QM.ManyBody.CoordinateScaling
open Set Filter Finset
open scoped Topology

namespace DFT.Continuum.General.Scaling.Recovery
noncomputable section

variable {d : ℕ} {ρ φ : Site d → ℝ}

variable {r : ℝ} {p : Plan ρ}

namespace Tiles
variable (T : Tiles φ r)

/-- Squared localization window. -/
def q (i : T.I) (x : Site d) := T.u i x ^ 2

/-- The localized amplitude. -/
def b (i : T.I) (x : Site d) := φ x * T.u i x

/-- Exact cell mass. -/
def m (i : T.I) := ∫ x, T.q i x ∂marginal φ

lemma bi (hc : Continuous φ) (hk : HasCompactSupport φ) (i : T.I) :
    Integrable (fun x ↦ T.b i x ^ 2) := by
  have h : HasCompactSupport (T.b i) := hk.mul_right (f' := T.u i)
  apply ((hc.mul (T.lip i).continuous).pow 2).integrable_of_hasCompactSupport
  simp only [sq]
  exact h.mul_right (f' := T.b i)

lemma mass (hc : Continuous φ) (i : T.I) : T.m i = ∫ x, T.b i x ^ 2 := by
  rw [m, marginal, integral_withDensity_eq_integral_toReal_smul
    ((show Continuous (fun x ↦ φ x ^ 2) from hc.pow 2).measurable.ennreal_ofReal)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp [smul_eq_mul, b, q, mul_pow, ENNReal.toReal_ofReal (sq_nonneg _)]

lemma split (x : Site d) : ∑ i, T.b i x ^ 2 = φ x ^ 2 := by
  simp only [b, mul_pow, ← mul_sum]
  by_cases hx : φ x = 0
  · simp [hx]
  rw [T.eq x hx, mul_one]

lemma qc (i : T.I) : Continuous (T.q i) := (T.lip i).continuous.pow 2

lemma qn (i : T.I) (x) : 0 ≤ T.q i x := sq_nonneg _

lemma qle (i : T.I) (x) : T.q i x ≤ 1 :=
  (single_le_sum (f := fun j ↦ T.q j x) (fun j _ ↦ T.qn j x) (mem_univ i)).trans (T.le x)

lemma qi [IsFiniteMeasure (marginal φ)] (i : T.I) : Integrable (T.q i) (marginal φ) :=
  .of_bound (T.qc i).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
    simpa [Real.norm_eq_abs, abs_of_nonneg (T.qn i x)] using T.qle i x)

lemma sum_q (hc : Continuous φ) : ∀ᵐ x ∂marginal φ, ∑ i, T.q i x = 1 := by
  apply (ae_withDensity_iff
    ((show Continuous (fun x ↦ φ x ^ 2) from hc.pow 2).measurable.ennreal_ofReal)).2
  exact ae_of_all _ fun x h ↦ T.eq x fun he ↦ h (by simp [he])

lemma total [IsProbabilityMeasure (marginal φ)] (hc : Continuous φ) : ∑ i, T.m i = 1 := by
  unfold m
  rw [← integral_finsetSum _ (fun i _ ↦ T.qi i), integral_congr_ae (T.sum_q hc)]
  simp

/-- Product of the two squared windows. -/
def weight (i j : T.I) (z : Config d 2) := T.q i (z 0) * T.q j (z 1)

lemma wi (p : Plan ρ) (i j : T.I) : Integrable (T.weight i j) p.law := by
  let _ := p.prob
  have hc : Continuous (T.weight i j) := by
    unfold weight
    exact ((T.qc i).comp (continuous_apply 0)).mul ((T.qc j).comp (continuous_apply 1))
  refine .of_bound hc.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ ?_)
  rw [weight, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (T.qn _ _) (T.qn _ _))]
  exact (mul_le_of_le_one_left (T.qn j _) (T.qle i _)).trans (T.qle j _)

/-- Finite plan obtained by independently localizing the two particles. -/
def initial (p : Plan ρ) (i j : T.I) := ∫ z, T.weight i j z ∂p.law

theorem coupled (p : Plan ρ) (hc : Continuous φ) (h : HalfLaw ρ (marginal φ)) :
    Coupled T.m (T.initial p) := by
  have he (k : Fin 2) (i : T.I) : (∫ z, T.q i (z k) ∂p.law) = T.m i := by
    have H := integral_map (coord p h k).measurable.aemeasurable
      ((T.qc i).aestronglyMeasurable (μ := p.law.map (fun x ↦ x k)))
    rw [(coord p h k).map_eq] at H
    exact H.symm
  have hs (k : Fin 2) := (coord p h k).quasiMeasurePreserving.ae (T.sum_q hc)
  constructor
  · exact fun i j ↦ integral_nonneg fun _ ↦ mul_nonneg (T.qn i _) (T.qn j _)
  · intro i
    unfold initial
    rw [← integral_finsetSum _ (fun j _ ↦ T.wi p i j), ← he 0 i]
    apply integral_congr_ae
    filter_upwards [hs 1] with z hz
    simp only [weight, ← mul_sum, hz, mul_one]
  intro j
  unfold initial
  rw [← integral_finsetSum _ (fun i _ ↦ T.wi p i j), ← he 1 j]
  apply integral_congr_ae
  filter_upwards [hs 0] with z hz
  simp only [weight, ← sum_mul, hz, one_mul]

end Tiles

end
end DFT.Continuum.General.Scaling.Recovery
