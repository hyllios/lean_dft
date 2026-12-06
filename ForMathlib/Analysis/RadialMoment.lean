/-
Copyright (c) 2026 Mihály A. Csirik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mihály A. Csirik, lean_dft contributors
-/
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Second angular moments of radial weights in three dimensions

Coordinate symmetry gives a scalar second-moment tensor. Its transverse complement
integrates to two thirds of the radial mass on each diagonal entry.

## Main results

* `moment_diagonal` evaluates each diagonal moment.
* `transverse_integral` evaluates the full projected integral.
-/

noncomputable section
namespace EuclideanSpace.RadialMoment

open MeasureTheory

local notation "FieldSpace" => EuclideanSpace ℝ (Fin 3)
open scoped ENNReal


def direction (k : FieldSpace) (i : Fin 3) : ℝ := k i / ‖k‖

theorem direction_bound (k : FieldSpace) (i : Fin 3) : |direction k i| ≤ 1 := by
  by_cases hk : k = 0
  · simp [direction, hk]
  · rw [direction, abs_div, abs_norm]
    exact (div_le_one (norm_pos_iff.mpr hk)).mpr (PiLp.norm_apply_le k i)

theorem direction_sq_sum (k : FieldSpace) (hk : k ≠ 0) :
    (∑ i, direction k i ^ 2) = 1 := by
  simp only [direction, div_pow, ← Finset.sum_div]
  have h : (∑ i : Fin 3, k i ^ 2) = ‖k‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs] using
      (PiLp.inner_apply k k : inner ℝ k k = ∑ i, inner ℝ (k i) (k i)).symm
  rw [h, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hk))]

private def reflect (i : Fin 3) : FieldSpace ≃ₗᵢ[ℝ] FieldSpace :=
  LinearIsometryEquiv.piLpCongrRight 2 fun j : Fin 3 =>
    if j = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

private theorem reflect_apply (i j : Fin 3) (k : FieldSpace) :
    reflect i k j = if j = i then -k j else k j := by
  simp only [reflect, LinearIsometryEquiv.piLpCongrRight_apply, PiLp.toLp_apply]
  split_ifs <;> rfl

private def permute (i j : Fin 3) : FieldSpace ≃ₗᵢ[ℝ] FieldSpace :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)

private theorem permute_apply (i j a : Fin 3) (k : FieldSpace) :
    permute i j k a = k (Equiv.swap i j a) := by
  rfl

variable (w : ℝ → ℝ)

def moment (i j : Fin 3) : ℝ :=
  ∫ k : FieldSpace, w ‖k‖ * direction k i * direction k j

theorem moment_offDiagonal (i j : Fin 3) (hij : i ≠ j) : moment w i j = 0 := by
  have h := (reflect i).measurePreserving.integral_comp
    (reflect i).toMeasurableEquiv.measurableEmbedding
    (fun k : FieldSpace => w ‖k‖ * direction k i * direction k j)
  have he : (fun k : FieldSpace =>
      w ‖reflect i k‖ * direction (reflect i k) i * direction (reflect i k) j) =
      fun k => -(w ‖k‖ * direction k i * direction k j) := by
    funext k
    simp only [LinearIsometryEquiv.norm_map, direction, reflect_apply,
      hij.symm, ↓reduceIte, neg_div]
    ring
  rw [he, integral_neg] at h
  change -moment w i j = moment w i j at h
  linarith

theorem moment_diagonal_eq (i j : Fin 3) : moment w i i = moment w j j := by
  have h := (permute i j).measurePreserving.integral_comp
    (permute i j).toMeasurableEquiv.measurableEmbedding
    (fun k : FieldSpace => w ‖k‖ * direction k i * direction k i)
  simpa only [LinearIsometryEquiv.norm_map, direction, permute_apply,
    Equiv.swap_apply_left, moment] using h.symm

theorem moment_integrable (hw : Integrable (fun k : FieldSpace => w ‖k‖)) (i j : Fin 3) :
    Integrable (fun k : FieldSpace => w ‖k‖ * direction k i * direction k j) := by
  have hd (a : Fin 3) : Measurable (fun k : FieldSpace => direction k a) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) a).measurable.div measurable_norm
  apply hw.norm.mono'
    ((hw.aestronglyMeasurable.mul (hd i).aestronglyMeasurable).mul
      (hd j).aestronglyMeasurable)
  refine ae_of_all _ fun k => ?_
  change ‖w ‖k‖ * direction k i * direction k j‖ ≤ ‖w ‖k‖‖
  simp only [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul_of_nonneg_left (direction_bound k j)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans
      (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (direction_bound k i) (abs_nonneg (w ‖k‖)))

theorem moment_diagonal (hw : Integrable (fun k : FieldSpace => w ‖k‖)) (i : Fin 3) :
    moment w i i = (∫ k : FieldSpace, w ‖k‖) / 3 := by
  have hs : (∑ j : Fin 3, moment w j j) = ∫ k : FieldSpace, w ‖k‖ := by
    change (∑ j : Fin 3, ∫ k : FieldSpace, w ‖k‖ * direction k j * direction k j) = _
    rw [← integral_finsetSum _ (fun j _ => moment_integrable w hw j j)]
    apply integral_congr_ae
    filter_upwards [(volume : Measure FieldSpace).ae_ne 0] with k hk
    calc
      ∑ j : Fin 3, w ‖k‖ * direction k j * direction k j =
          w ‖k‖ * ∑ j, direction k j ^ 2 := by
            simp only [Finset.mul_sum, pow_two, mul_assoc]
      _ = w ‖k‖ := by rw [direction_sq_sum k hk, mul_one]
  have he : (∑ j : Fin 3, moment w j j) = 3 * moment w i i := by
    calc
      _ = ∑ _j : Fin 3, moment w i i := Finset.sum_congr rfl fun j _ =>
        moment_diagonal_eq w j i
      _ = _ := by simp
  linarith

/-- The angular transverse projector integrates to two thirds of the radial
mass on the diagonal and vanishes away from it. -/
theorem transverse_integral (hw : Integrable (fun k : FieldSpace => w ‖k‖)) (i j : Fin 3) :
    (∫ k : FieldSpace, w ‖k‖ * ((if i = j then 1 else 0) - direction k i * direction k j)) =
      (2 / 3 : ℝ) * (∫ k : FieldSpace, w ‖k‖) * (if i = j then 1 else 0) := by
  have he : (fun k : FieldSpace =>
      w ‖k‖ * ((if i = j then 1 else 0) - direction k i * direction k j)) =
      fun k => w ‖k‖ * (if i = j then 1 else 0) -
        w ‖k‖ * direction k i * direction k j := by funext k; ring
  rw [he, integral_sub (hw.mul_const _) (moment_integrable w hw i j), integral_mul_const]
  change _ - moment w i j = _
  by_cases hij : i = j
  · subst j
    simp only [↓reduceIte, moment_diagonal w hw i]
    ring
  · simp only [hij, ite_false, moment_offDiagonal w i j hij]
    ring

end EuclideanSpace.RadialMoment
