/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.HydrogenPair
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Spatial dipole matrix elements of the hydrogen pair

## Main results

* `dipole_moment_pair` evaluates the squared dipole against two polynomially
  weighted hydrogen densities in six-dimensional space.
-/

namespace QM.Dispersion

open MeasureTheory Set Real
open scoped RealInnerProductSpace
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "μ" => (Measure.prod (volume : Measure E) volume)

/-- The normalized 1s density times a power of twice the radius. -/
noncomputable def slaterMoment (k : ℕ) (x : E) : ℝ :=
  (2 * ‖x‖) ^ k * exp (-2 * ‖x‖) / π

theorem slaterMoment_nonneg (k : ℕ) (x : E) : 0 ≤ slaterMoment k x := by
  unfold slaterMoment; positivity

theorem integral_slaterMoment (k : ℕ) :
    (∫ x, slaterMoment k x) = (k + 2).factorial / (2 : ℝ) := by
  let f := fun r : ℝ => (2 * r) ^ k * exp (-2 * r) / π
  change (∫ x : E, f ‖x‖) = _
  rw [integral_fun_norm_addHaar]
  simp only [finrank_euclideanSpace_fin, Nat.reduceSub, nsmul_eq_mul, Nat.cast_ofNat,
    smul_eq_mul, Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one,
    one_pow, one_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ π * 4 / 3)]
  have he (r : ℝ) : r ^ 2 * f r = (2 ^ k / π) * (r ^ (k + 2) * exp (-(2 * r))) := by
    dsimp [f]; rw [mul_pow, pow_add]; ring
  simp_rw [he]
  rw [integral_const_mul]
  have hg := integral_rpow_mul_exp_neg_mul_Ioi (a := (k + 2 : ℕ) + 1) (r := 2)
    (by positivity) (by norm_num)
  simp only [add_sub_cancel_right, rpow_natCast, Gamma_nat_eq_factorial] at hg
  rw [hg, ← Nat.cast_one (R := ℝ), ← Nat.cast_add, rpow_natCast]
  simp only [Nat.cast_one, pow_succ, one_div, inv_pow]
  field_simp
  ring

theorem integrable_slaterMoment (k : ℕ) : Integrable (slaterMoment k) :=
  .of_integral_ne_zero ((integral_slaterMoment k).trans_ne (by positivity))

theorem slaterMoment_mul_norm (k j : ℕ) (x : E) :
    slaterMoment k x * ‖x‖ ^ j = (2 : ℝ)⁻¹ ^ j * slaterMoment (k + j) x := by
  unfold slaterMoment
  rw [pow_add, mul_pow 2 ‖x‖ j, inv_pow]
  field_simp

theorem integrable_slaterMoment_norm (k j : ℕ) :
    Integrable (fun x => slaterMoment k x * ‖x‖ ^ j) := by
  simp_rw [slaterMoment_mul_norm]
  exact (integrable_slaterMoment _).const_mul _

theorem integrable_slaterMoment_one_add_norm (k j : ℕ) :
    Integrable (fun x => slaterMoment k x * (1 + ‖x‖) ^ j) := by
  induction j generalizing k with
  | zero => simpa using integrable_slaterMoment k
  | succ j ih =>
    apply ((ih k).add ((ih (k + 1)).const_mul (1 / 2 : ℝ))).congr
    filter_upwards with x
    have hh := slaterMoment_mul_norm k 1 x
    simp only [pow_one] at hh
    change slaterMoment k x * (1 + ‖x‖) ^ j + 1 / 2 * (slaterMoment (k + 1) x * (1 + ‖x‖) ^ j) = _
    rw [pow_succ]
    linear_combination - (1 + ‖x‖) ^ j * hh

private theorem secondMoment (k : ℕ) :
    (∫ x, slaterMoment k x * ‖x‖ ^ 2) = (k + 4).factorial / (8 : ℝ) := by
  simp_rw [slaterMoment_mul_norm]
  rw [integral_const_mul, integral_slaterMoment]
  ring

private theorem integrable_projection (k : ℕ) (u : E) :
    Integrable (fun x => slaterMoment k x * ⟪u, x⟫ ^ 2) := by
  apply ((integrable_slaterMoment_norm k 2).const_mul (‖u‖ ^ 2)).mono'
    (by apply Continuous.aestronglyMeasurable; unfold slaterMoment; fun_prop)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (slaterMoment_nonneg ..) (sq_nonneg _))]
  have hb := sq_le_sq' (abs_le.mp (abs_real_inner_le_norm u x)).1
    (abs_le.mp (abs_real_inner_le_norm u x)).2
  calc _ ≤ slaterMoment k x * (‖u‖ * ‖x‖) ^ 2 :=
           mul_le_mul_of_nonneg_left hb (slaterMoment_nonneg ..)
       _ = _ := by ring

/-- Isotropy of the second moment, including its radial normalization. -/
theorem slater_projection_moment (k : ℕ) (u : E) :
    (∫ x, slaterMoment k x * ⟪u, x⟫ ^ 2) = ‖u‖ ^ 2 * ((k + 4).factorial / (24 : ℝ)) := by
  let A := fun v : E => ∫ x, slaterMoment k x * ⟪v, x⟫ ^ 2
  have inv (T : E ≃ₗᵢ[ℝ] E) (v : E) : A (T v) = A v := by
    have h := T.measurePreserving.integral_comp T.toHomeomorph.measurableEmbedding
      (fun x => slaterMoment k x * ⟪T v, x⟫ ^ 2)
    simpa [A, slaterMoment, T.inner_map_map] using h.symm
  have unit (v w : E) (he : ‖v‖ = ‖w‖) : A v = A w := by
    rw [← Submodule.reflection_sub he]
    exact (inv _ _).symm
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hb (i : Fin 3) : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
  have sum : ∑ i, A (b i) = (k + 4).factorial / (8 : ℝ) := by
    unfold A
    rw [← integral_finsetSum _ (fun i _ => integrable_projection k (b i)), ← secondMoment]
    apply integral_congr_ae
    filter_upwards with x
    rw [← Finset.mul_sum, b.sum_sq_inner_right]
  have hunit (v : E) (hv : ‖v‖ = 1) : A v = (k + 4).factorial / (24 : ℝ) := by
    simp_rw [fun i => unit (b i) v ((hb i).trans hv.symm)] at sum
    simp at sum
    linarith
  by_cases hu : u = 0
  · simp [hu]
  let v := ‖u‖⁻¹ • u
  have hv : ‖v‖ = 1 := by simp [v, norm_smul, norm_ne_zero_iff.mpr hu]
  have he : u = ‖u‖ • v := by simp [v, smul_smul, norm_ne_zero_iff.mpr hu]
  calc _ = ∫ x, ‖u‖ ^ 2 * (slaterMoment k x * ⟪v, x⟫ ^ 2) := by
              apply integral_congr_ae; filter_upwards with x
              nth_rw 1 [he]
              rw [real_inner_smul_left]; ring
       _ = _ := by rw [integral_const_mul, ← hunit v hv]

/-- Dipole-dipole interaction for separation along n. -/
noncomputable def hydrogenDipole (n x y : E) : ℝ :=
  ⟪x, y⟫ - 3 * ⟪n, x⟫ * ⟪n, y⟫

theorem hydrogenDipole_bound {n : E} (hn : ‖n‖ = 1) (x y : E) :
    |hydrogenDipole n x y| ≤ 4 * (‖x‖ * ‖y‖) := by
  unfold hydrogenDipole
  apply (abs_sub ..).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
  have hx := abs_real_inner_le_norm n x
  have hy := abs_real_inner_le_norm n y
  rw [hn, one_mul] at hx hy
  nlinarith only [abs_real_inner_le_norm x y, mul_le_mul hx hy (abs_nonneg _) (norm_nonneg _)]

private theorem dipole_lin (n x y : E) :
    hydrogenDipole n x y = ⟪x - (3 * ⟪n, x⟫) • n, y⟫ := by
  simp [hydrogenDipole, inner_sub_left, real_inner_smul_left]

/-- The factor 2/3 from the two angular integrations is obtained here
directly in the physical volume measure. -/
theorem dipole_moment_pair {n : E} (hn : ‖n‖ = 1) (i j : ℕ) :
    (∫ p : E × E, slaterMoment i p.1 * slaterMoment j p.2 * hydrogenDipole n p.1 p.2 ^ 2 ∂μ) =
      ((i + 4).factorial : ℝ) * (j + 4).factorial / 96 := by
  have hi : Integrable (fun p : E × E => slaterMoment i p.1 * slaterMoment j p.2 *
      hydrogenDipole n p.1 p.2 ^ 2) μ := by
    apply (((integrable_slaterMoment_norm i 2).mul_prod (integrable_slaterMoment_norm j 2)).const_mul 16).mono'
      (by apply Continuous.aestronglyMeasurable; unfold slaterMoment hydrogenDipole; fun_prop)
    filter_upwards with p
    have hp := hydrogenDipole_bound hn p.1 p.2
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hp 2
    rw [sq_abs] at hsq
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (slaterMoment_nonneg ..)
      (slaterMoment_nonneg ..)) (sq_nonneg _))]
    calc _ ≤ (slaterMoment i p.1 * slaterMoment j p.2) * (4 * (‖p.1‖ * ‖p.2‖)) ^ 2 :=
               mul_le_mul_of_nonneg_left hsq (mul_nonneg (slaterMoment_nonneg ..) (slaterMoment_nonneg ..))
         _ = _ := by ring
  rw [integral_prod _ hi]
  let a := fun x => x - (3 * ⟪n, x⟫) • n
  have hn2 (x : E) : ‖a x‖ ^ 2 = ‖x‖ ^ 2 + 3 * ⟪n, x⟫ ^ 2 := by
    simp [a, norm_sub_sq_real, norm_smul, real_inner_smul_right, real_inner_comm x n, hn]
    rw [mul_pow, sq_abs]; ring
  let C := ((j + 4).factorial : ℝ) / 24
  have row (x : E) : (∫ y, slaterMoment i x * slaterMoment j y * hydrogenDipole n x y ^ 2) =
      C * (slaterMoment i x * ‖x‖ ^ 2 + 3 * (slaterMoment i x * ⟪n, x⟫ ^ 2)) := by
    simp_rw [dipole_lin, mul_assoc]
    rw [integral_const_mul, slater_projection_moment]
    change slaterMoment i x * (‖a x‖ ^ 2 * C) = _
    rw [hn2]; ring
  simp_rw [row]
  rw [integral_const_mul, integral_add (integrable_slaterMoment_norm i 2)
    ((integrable_projection i n).const_mul 3), integral_const_mul, secondMoment, slater_projection_moment, hn]
  dsimp [C]; ring

end QM.Dispersion
