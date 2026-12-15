/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Schrodinger.Basis.Cartesian
import QM.Dispersion.Channels.FluxIntegration
import QM.Schrodinger.Kato.HydrogenCusp
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Fourier decay of a hydrogenic orbital and density

The wave vector includes the factor of two pi. We use Cartesian integration
by parts to avoid any regularity assumption at the nucleus.

## Main results

* `hydrogen_transform` computes the whole-space transform.
* `density_transform` and `density_tail` identify the leading density coefficient.
-/

namespace QM.Schrodinger.Basis

open MeasureTheory Filter Topology QM.Schrodinger.Kato
open scoped RealInnerProductSpace
noncomputable section

/-- Cosine transform with wave vector `k`. -/
def cosine (f : R3 → ℝ) (k : R3) := ∫ x, f x * Real.cos ⟪k, x⟫

/-- Yukawa kernel in three space dimensions. -/
def screened (Z : ℝ) (x : R3) := hydrogen Z x / ‖x‖

variable {Z : ℝ} {x : R3}

private lemma regular : ∀ᵐ x : R3, x ≠ 0 := by simp [ae_iff]

lemma mass (hZ : 0 < Z) : (∫ x, hydrogen Z x) = 8 * Real.pi / Z ^ 3 :=
  integral_exp_neg_mul_norm hZ

lemma screened_mass (hZ : 0 < Z) : (∫ x, screened Z x) = 4 * Real.pi / Z ^ 2 := by
  have he (y : R3) : hydrogenDensity (Z / 2) 0 y / ‖y - 0‖ =
      ((Z / 2) ^ 3 / Real.pi) * screened Z y := by
    rw [hydrogenDensity, sub_zero, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      screened, hydrogen, mul_div_assoc]
  have h := integral_hydrogenDensity_div_dist (half_pos hZ) 0
  simp_rw [he] at h
  rw [integral_const_mul] at h
  apply mul_left_cancel₀ (show (Z / 2) ^ 3 / Real.pi ≠ 0 by positivity)
  rw [h]
  field_simp
  ring

lemma hydrogen_int (hZ : 0 < Z) : Integrable (hydrogen Z) :=
  Integrable.of_integral_ne_zero (by rw [mass hZ]; positivity)

lemma screened_int (hZ : 0 < Z) : Integrable (screened Z) :=
  Integrable.of_integral_ne_zero (by rw [screened_mass hZ]; positivity)

lemma hydrogen_diff (Z : ℝ) (hx : x ≠ 0) : DifferentiableAt ℝ (hydrogen Z) x :=
  (((norm_diff hx).const_mul Z).neg).exp

lemma D_hydrogen (Z : ℝ) (i : Fin 3) (hx : x ≠ 0) :
    D i (hydrogen Z) x = -Z * (radial i x * hydrogen Z x) := by
  have hd := (((norm_diff hx).hasFDerivAt.const_mul Z).neg).exp
  change HasFDerivAt (hydrogen Z) _ x at hd
  rw [D, hd.fderiv, ← D_norm hx]
  unfold D hydrogen
  simp only [smul_apply, neg_apply, Pi.neg_apply, smul_eq_mul]
  ring

variable (k : R3)

private lemma cos_int {f : R3 → ℝ} (hf : Integrable f) :
    Integrable (fun x => f x * Real.cos ⟪k, x⟫) :=
  hf.mul_bdd (by fun_prop) (Eventually.of_forall fun _ => Real.abs_cos_le_one _)

private lemma sin_int {f : R3 → ℝ} (hf : Integrable f) :
    Integrable (fun x => f x * Real.sin ⟪k, x⟫) :=
  hf.mul_bdd (by fun_prop) (Eventually.of_forall fun _ => Real.abs_sin_le_one _)

private lemma r_int {f : R3 → ℝ} (hf : Integrable f) (i : Fin 3) :
    Integrable (fun x => radial i x * f x) :=
  hf.bdd_mul (radial_meas i).aestronglyMeasurable (Eventually.of_forall (radial_bound i))

private lemma D_sin (i : Fin 3) (x : R3) :
    D i (fun x => Real.sin ⟪k, x⟫) x = Real.cos ⟪k, x⟫ * k i := by
  have hd := (innerSL ℝ k).hasFDerivAt (x := x) |>.sin
  change HasFDerivAt (fun x => Real.sin ⟪k, x⟫) _ x at hd
  rw [D, hd.fderiv]
  simp [EuclideanSpace.inner_single_right]

private lemma D_cos (i : Fin 3) (x : R3) :
    D i (fun x => Real.cos ⟪k, x⟫) x = -Real.sin ⟪k, x⟫ * k i := by
  have hd := (innerSL ℝ k).hasFDerivAt (x := x) |>.cos
  change HasFDerivAt (fun x => Real.cos ⟪k, x⟫) _ x at hd
  rw [D, hd.fderiv]
  simp [EuclideanSpace.inner_single_right]

private lemma parts {f g : R3 → ℝ} (i : Fin 3) (hf : ∀ x ≠ 0, DifferentiableAt ℝ f x)
    (hg : Differentiable ℝ g) (ha : Integrable (fun x => D i f x * g x))
    (hb : Integrable (fun x => f x * D i g x)) (hc : Integrable (fun x => f x * g x)) :
    (∫ x, f x * D i g x) = -(∫ x, D i f x * g x) := by
  simpa only [D, EuclideanSpace.basisFun_apply] using
    QM.Dispersion.coordinate_flux_ibp i f g hf hg
      (by simpa only [D, EuclideanSpace.basisFun_apply] using ha)
      (by simpa only [D, EuclideanSpace.basisFun_apply] using hb) hc

private def prodD (Z : ℝ) (i : Fin 3) := D i (radial i * hydrogen Z)

private lemma product (Z : ℝ) (i : Fin 3) (hx : x ≠ 0) :
    prodD Z i x = screened Z x - radial i x * (radial i x * screened Z x) -
      Z * (radial i x * (radial i x * hydrogen Z x)) := by
  rw [prodD, D, fderiv_mul (radial_diff hx i) (hydrogen_diff Z hx), add_apply,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  change radial i x * D i (hydrogen Z) x + hydrogen Z x * D i (radial i) x = _
  rw [D_hydrogen Z i hx, D_radial hx, screened]
  ring

private lemma product_int (hZ : 0 < Z) (i : Fin 3) : Integrable (prodD Z i) :=
  (((screened_int hZ).sub (r_int (r_int (screened_int hZ) i) i)).sub
    ((r_int (r_int (hydrogen_int hZ) i) i).const_mul Z)).congr
      (regular.mono fun _ hx => (product Z i hx).symm)

private lemma first (hZ : 0 < Z) (i : Fin 3) :
    cosine (hydrogen Z) k * k i =
      Z * ∫ x, radial i x * hydrogen Z x * Real.sin ⟪k, x⟫ := by
  have he : (fun x => D i (hydrogen Z) x * Real.sin ⟪k, x⟫) =ᵐ[volume]
      (fun x => -Z * (radial i x * hydrogen Z x * Real.sin ⟪k, x⟫)) := by
    filter_upwards [regular] with x hx
    rw [D_hydrogen Z i hx, mul_assoc]
  have hi := ((sin_int k (r_int (hydrogen_int hZ) i)).const_mul (-Z)).congr he.symm
  have ht := parts i (fun _ hx => hydrogen_diff Z hx) (g := fun x => Real.sin ⟪k, x⟫)
    ((innerSL ℝ k).differentiable.sin) hi (by
      simp_rw [D_sin, ← mul_assoc]
      exact (cos_int k (hydrogen_int hZ)).mul_const _) (sin_int k (hydrogen_int hZ))
  simp_rw [D_sin, ← mul_assoc] at ht
  rw [integral_mul_const, integral_congr_ae he, integral_const_mul, neg_mul, neg_neg] at ht
  exact ht

private lemma second (hZ : 0 < Z) (i : Fin 3) : cosine (prodD Z i) k =
    (∫ x, radial i x * hydrogen Z x * Real.sin ⟪k, x⟫) * k i := by
  have hh := r_int (hydrogen_int hZ) i
  have he : (fun x => (radial i * hydrogen Z) x * D i (fun x => Real.cos ⟪k, x⟫) x) =
      fun x => -(radial i x * hydrogen Z x * Real.sin ⟪k, x⟫ * k i) := by
    funext x
    rw [Pi.mul_apply, D_cos]
    ring
  have ht := parts (f := radial i * hydrogen Z) (g := fun x => Real.cos ⟪k, x⟫) i
    (fun _ hx => (radial_diff hx i).mul (hydrogen_diff Z hx))
    ((innerSL ℝ k).differentiable.cos) (cos_int k (product_int hZ i))
    (by rw [he]; exact ((sin_int k hh).mul_const _).neg) (cos_int k hh)
  rw [he, integral_neg, integral_mul_const, neg_inj] at ht
  exact ht.symm

private lemma sum_prod (hZ : 0 < Z) :
    ∑ i, cosine (prodD Z i) k =
      2 * cosine (screened Z) k - Z * cosine (hydrogen Z) k := by
  have he (x : R3) (hx : x ≠ 0) :
      ∑ i, prodD Z i x * Real.cos ⟪k, x⟫ =
        2 * (screened Z x * Real.cos ⟪k, x⟫) - Z * (hydrogen Z x * Real.cos ⟪k, x⟫) := by
    have hh (i : Fin 3) : prodD Z i x =
        screened Z x - radial i x ^ 2 * (screened Z x + Z * hydrogen Z x) := by
      rw [product Z i hx]
      ring
    rw [← Finset.sum_mul]
    simp_rw [hh]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, radial_sum hx]
    norm_num
    ring
  unfold cosine
  rw [← integral_finsetSum _ (fun i _ => cos_int k (product_int hZ i)),
    integral_congr_ae (regular.mono he), integral_sub ((cos_int k (screened_int hZ)).const_mul _)
      ((cos_int k (hydrogen_int hZ)).const_mul _), integral_const_mul, integral_const_mul]

lemma screened_relation (hZ : 0 < Z) :
    (Z ^ 2 + ‖k‖ ^ 2) * cosine (hydrogen Z) k = 2 * Z * cosine (screened Z) k := by
  have he (i : Fin 3) : Z * cosine (prodD Z i) k = cosine (hydrogen Z) k * k i ^ 2 := by
    rw [second k hZ, ← mul_assoc, ← first k hZ]
    ring
  have heq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => he i)
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_prod k hZ] at heq
  have hn : ‖k‖ ^ 2 = ∑ i, k i ^ 2 := by
    simpa [Real.norm_eq_abs] using EuclideanSpace.norm_sq_eq k
  rw [hn]
  linarith

private lemma parameter_derivative (hZ : 0 < Z) :
    HasDerivAt (fun z => cosine (screened z) k) (-cosine (hydrogen Z) k) Z := by
  let F (z : ℝ) (x : R3) := screened z x * Real.cos ⟪k, x⟫
  let G (z : ℝ) (x : R3) := -(hydrogen z x * Real.cos ⟪k, x⟫)
  have hs : Set.Ioi (Z / 2) ∈ 𝓝 Z := lt_mem_nhds (half_lt_self hZ)
  have hm : ∀ᶠ z in 𝓝 Z, AEStronglyMeasurable (F z) := by
    filter_upwards [hs] with z hz
    exact (cos_int k (screened_int ((half_pos hZ).trans hz))).aestronglyMeasurable
  have hb (x : R3) (z : ℝ) (hz : Z / 2 < z) : ‖G z x‖ ≤ hydrogen (Z / 2) x := by
    unfold G hydrogen
    rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    apply le_trans (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _))
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hz.le (norm_nonneg _)))
  have hd (x : R3) (hx : x ≠ 0) (z : ℝ) :
      HasDerivAt (fun t => F t x) (G z x) z := by
    unfold F G screened hydrogen
    have hh := ((((hasDerivAt_id' z).mul_const ‖x‖).neg.exp).div_const ‖x‖).mul_const
      (Real.cos ⟪k, x⟫)
    convert hh using 1
    simp only [Pi.neg_apply]
    field_simp [norm_ne_zero_iff.mpr hx]
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hm
    (cos_int k (screened_int hZ)) (F' := G) (cos_int k (hydrogen_int hZ)).neg.aestronglyMeasurable
    (Eventually.of_forall fun x z hz => hb x z hz) (hydrogen_int (half_pos hZ))
    (regular.mono fun x hx z _ => hd x hx z)
  have ht := hh.2
  unfold G at ht
  rw [integral_neg] at ht
  exact ht

private def invariant (k : R3) (Z : ℝ) := (Z ^ 2 + ‖k‖ ^ 2) * cosine (screened Z) k

private lemma independent (hZ : 0 < Z) {b : ℝ} (hb : 0 < b) :
    invariant k Z = invariant k b := by
  have hd (z : ℝ) (hz : 0 < z) : HasDerivAt (invariant k) 0 z := by
    have hh := (((hasDerivAt_id' z).pow 2).add_const (‖k‖ ^ 2)).mul
      (parameter_derivative k hz)
    convert hh using 1
    · rfl
    norm_num [Pi.pow_apply]
    linarith [screened_relation k hz]
  exact isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z hz).deriv) hZ hb

private lemma screened_error (hZ : 0 < Z) :
    |cosine (screened Z) k - 4 * Real.pi / Z ^ 2| ≤ ‖k‖ * (8 * Real.pi / Z ^ 3) := by
  rw [cosine, ← screened_mass hZ, ← integral_sub (cos_int k (screened_int hZ))
    (screened_int hZ), ← mass hZ, ← integral_const_mul, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ((hydrogen_int hZ).const_mul ‖k‖)
  filter_upwards [regular] with x hx
  have hc : |Real.cos ⟪k, x⟫ - 1| ≤ ‖k‖ * ‖x‖ := by
    simpa using (Real.abs_cos_sub_cos_le ⟪k, x⟫ 0).trans (by
      rw [sub_zero]; exact abs_real_inner_le_norm k x : |⟪k, x⟫ - 0| ≤ ‖k‖ * ‖x‖)
  have hp : 0 < screened Z x := div_pos (Real.exp_pos _) (norm_pos_iff.mpr hx)
  rw [Real.norm_eq_abs, ← mul_sub_one, abs_mul, abs_of_pos hp]
  apply le_trans (mul_le_mul_of_nonneg_left hc hp.le)
  unfold screened
  exact le_of_eq (by field_simp [norm_ne_zero_iff.mpr hx])

private lemma invariant_limit : Tendsto (invariant k) atTop (𝓝 (4 * Real.pi)) := by
  let A (z : ℝ) := z ^ 2 * cosine (screened z) k
  have ht : Tendsto A atTop (𝓝 (4 * Real.pi)) := by
    have hh := tendsto_id.const_div_atTop (8 * Real.pi * ‖k‖)
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    · exact Eventually.of_forall fun _ => norm_nonneg _
    filter_upwards [eventually_gt_atTop 0] with b hb
    change ‖A b - 4 * Real.pi‖ ≤ 8 * Real.pi * ‖k‖ / b
    have he : A b - 4 * Real.pi = b ^ 2 * (cosine (screened b) k - 4 * Real.pi / b ^ 2) := by
      unfold A
      field_simp
    rw [he, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    apply le_trans (mul_le_mul_of_nonneg_left (screened_error k hb) (sq_nonneg _))
    exact le_of_eq (by field_simp)
  have hn := (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
  have hc := ht.add ((ht.mul hn).const_mul (‖k‖ ^ 2))
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hc
  apply hc.congr'
  filter_upwards [eventually_gt_atTop 0] with b hb
  simp only [A, invariant]
  field_simp

/-- Cosine transform of the screened Coulomb kernel. -/
theorem screened_transform (hZ : 0 < Z) :
    cosine (screened Z) k = 4 * Real.pi / (Z ^ 2 + ‖k‖ ^ 2) := by
  have he : Tendsto (invariant k) atTop (𝓝 (invariant k Z)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with b hb
    exact independent k hZ hb
  rw [eq_div_iff (by positivity), mul_comm]
  exact tendsto_nhds_unique he (invariant_limit k)

/-- Exact hydrogenic cosine coefficient. -/
theorem hydrogen_cosine (hZ : 0 < Z) :
    cosine (hydrogen Z) k = 8 * Real.pi * Z / (Z ^ 2 + ‖k‖ ^ 2) ^ 2 := by
  have hh := screened_relation k hZ
  rw [screened_transform k hZ] at hh
  have hn : 0 < Z ^ 2 + ‖k‖ ^ 2 := by positivity
  rw [eq_div_iff (by positivity), sq (Z ^ 2 + ‖k‖ ^ 2), ← mul_assoc,
    mul_comm (cosine (hydrogen Z) k) (Z ^ 2 + ‖k‖ ^ 2), hh]
  field_simp
  norm_num

/-- Unnormalized whole-space Fourier transform, in angular wave numbers. -/
def transform (f : R3 → ℝ) (k : R3) : ℂ :=
  ∫ x, (f x : ℂ) * Complex.exp (-(⟪k, x⟫ : ℂ) * Complex.I)

lemma even_transform {f : R3 → ℝ} (hi : Integrable f) (he : ∀ x, f (-x) = f x) :
    transform f k = (cosine f k : ℂ) := by
  let F (x : R3) := (f x : ℂ) * Complex.exp (-(⟪k, x⟫ : ℂ) * Complex.I)
  have hF : Integrable F :=
    hi.ofReal.mul_bdd (by fun_prop) (c := 1)
      (Eventually.of_forall fun x => by simp [Complex.norm_exp])
  have hs : (∫ x, f x * Real.sin ⟪k, x⟫) = 0 := by
    have hh := integral_neg_eq_self (fun x => f x * Real.sin ⟪k, x⟫) volume
    simp only [he, inner_neg_right, Real.sin_neg, mul_neg, integral_neg] at hh
    exact neg_eq_self.mp hh
  change (∫ x, F x) = _
  apply Complex.ext
  · have hh := integral_re hF
    simpa [F, Complex.exp_re, Complex.exp_im, cosine] using hh.symm
  · have hh := integral_im hF
    simpa [F, Complex.exp_re, Complex.exp_im, integral_neg, hs] using hh.symm

/-- Hydrogenic orbital, including the zero wave vector. -/
theorem hydrogen_transform (hZ : 0 < Z) :
    transform (hydrogen Z) k = ((8 * Real.pi * Z / (Z ^ 2 + ‖k‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
  rw [even_transform k (hydrogen_int hZ) (fun x => by simp [hydrogen]), hydrogen_cosine k hZ]

/-- Normalized hydrogen density at the origin. -/
theorem density_transform (hZ : 0 < Z) :
    transform (hydrogenDensity Z 0) k = ((16 * Z ^ 4 / (4 * Z ^ 2 + ‖k‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
  rw [even_transform k (integrable_hydrogenDensity hZ 0) (fun x => by simp [hydrogenDensity])]
  have he : cosine (hydrogenDensity Z 0) k =
      Z ^ 3 / Real.pi * cosine (hydrogen (2 * Z)) k := by
    simp only [cosine, hydrogenDensity, hydrogen, sub_zero, mul_assoc, integral_const_mul]
  rw [he, hydrogen_cosine k (by positivity), show (2 * Z) ^ 2 = 4 * Z ^ 2 by ring]
  congr 1
  field_simp
  ring

/-- The leading coefficient in the density tail is the cusp coefficient
times the density at the nucleus. -/
theorem density_tail (hZ : 0 < Z) :
    Tendsto (fun k : R3 => ‖k‖ ^ 4 • transform (hydrogenDensity Z 0) k)
      (Bornology.cobounded R3) (𝓝 ((16 * Real.pi * Z * hydrogenDensity Z 0 0 : ℝ) : ℂ)) := by
  have he : 16 * Real.pi * Z * hydrogenDensity Z 0 0 = 16 * Z ^ 4 := by
    simp [hydrogenDensity]
    field_simp
  rw [he]
  have ht := (tendsto_norm_cobounded_atTop (E := R3)).inv_tendsto_atTop
  have hh := ((((ht.pow 2).const_mul (4 * Z ^ 2)).add_const 1).pow 2)
  have hl := (tendsto_const_nhds (x := 16 * Z ^ 4)).div hh (by norm_num)
  norm_num at hl
  apply (Complex.continuous_ofReal.continuousAt.tendsto.comp hl).congr'
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 0)] with k hk
  rw [density_transform k hZ, Complex.real_smul, ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  change 16 * Z ^ 4 / (4 * Z ^ 2 * (‖k‖ ^ 2)⁻¹ + 1) ^ 2 = _
  field_simp

end

end QM.Schrodinger.Basis
