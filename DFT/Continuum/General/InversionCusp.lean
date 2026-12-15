/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.General.Inversion
import QM.Dispersion.Channels.FluxIntegration
import QM.Schrodinger.Kato.HydrogenCusp

/-!
# Inversion of the hydrogenic two-electron density

No differentiability at the nucleus is required. The flux identity uses
integration along almost every Cartesian line.

## Main results

* `coulomb_transform` completes the square on the punctured trial domain.
* `coulomb_inversion` realizes twice the hydrogenic density.
* `inverse_off_nucleus` identifies the inverted potential away from the cusp.
-/

namespace DFT.Continuum.General.Inversion.Cusp

open MeasureTheory Filter Topology QM.Schrodinger.Kato QM.Schrodinger.Basis
noncomputable section

/-- Stable trial domain admitting a cusp at zero. -/
structure Trial (f : R3 → ℝ) : Prop where
  diff : ∀ x ≠ 0, DifferentiableAt ℝ f x
  lp : MemLp f 2
  kinetic : ∀ i, MemLp (D i f) 2
  coulomb : Integrable (fun x => f x ^ 2 / ‖x‖)

/-- Coulomb attraction with charge `Z`. -/
def attraction (Z : ℝ) (x : R3) := -(Z / ‖x‖)

/-- Normalized hydrogenic orbital. -/
def orbital (Z : ℝ) (x : R3) := Real.sqrt (Z ^ 3 / Real.pi) * hydrogen Z x

variable {x : R3} {f : R3 → ℝ} {Z : ℝ}

private lemma regular : ∀ᵐ x : R3, x ≠ 0 := by simp [ae_iff]

private def flux (i : Fin 3) (f : R3 → ℝ) (x : R3) := radial i x * f x ^ 2

private lemma flux_diff (hf : Trial f) (i : Fin 3) (x : R3) (hx : x ≠ 0) :
    DifferentiableAt ℝ (flux i f) x := (radial_diff hx i).mul ((hf.diff x hx).pow 2)

private lemma flux_deriv (hf : Trial f) (i : Fin 3) (hx : x ≠ 0) :
    D i (flux i f) x = (1 - radial i x ^ 2) * (f x ^ 2 / ‖x‖) +
      2 * (radial i x * f x) * D i f x := by
  have hh : D i (flux i f) x = radial i x * (f x * D i f x + f x * D i f x) +
      f x ^ 2 * D i (radial i) x := by
    unfold flux
    simp only [D, sq, fderiv_fun_mul (radial_diff hx i)
      ((hf.diff x hx).fun_mul (hf.diff x hx)), fderiv_fun_mul (hf.diff x hx) (hf.diff x hx),
      add_apply, smul_apply, smul_eq_mul]
  rw [hh, D_radial hx]
  ring

private lemma flux_zero (hf : Trial f) (i : Fin 3) :
    Integrable (D i (flux i f)) ∧ ∫ x, D i (flux i f) x = 0 := by
  have hb : ∀ᵐ x, ‖1 - radial i x ^ 2‖ ≤ (1 : ℝ) := by
    filter_upwards with x
    have h := (sq_le_one_iff_abs_le_one _).mpr (radial_bound i x)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h)]
    exact sub_le_self _ (sq_nonneg _)
  have hi := hf.coulomb.bdd_mul
    (f := fun x => 1 - radial i x ^ 2)
    (measurable_const.sub ((radial_meas i).pow_const _)).aestronglyMeasurable hb
  have hc : Integrable (fun x => 2 * (radial i x * f x) * D i f x) := by
    simpa only [Pi.mul_def, ← mul_assoc] using
      (((radial_lp hf.lp i).integrable_mul (hf.kinetic i)).const_mul 2)
  have hd : Integrable (D i (flux i f)) :=
    (hi.add hc).congr (regular.mono fun _ hx => (flux_deriv hf i hx).symm)
  have hw : Integrable (flux i f) := hf.lp.integrable_sq.bdd_mul
    (radial_meas i).aestronglyMeasurable (Eventually.of_forall (radial_bound i))
  refine ⟨hd, ?_⟩
  have h := QM.Dispersion.coordinate_flux_ibp i (flux i f) (fun _ => 1)
    (flux_diff hf i) (differentiable_const _) (by unfold D at hd; simpa using hd)
    (by simp) (by simpa using hw)
  simpa [D] using h

/-- Ground-state factorization of the Coulomb energy, including cusped trials. -/
theorem coulomb_transform (Z : ℝ) (hf : Trial f) :
    energy (attraction Z) f + Z ^ 2 / 2 * (∫ x, f x ^ 2) =
      (∑ i, ∫ x, (D i f x + Z * (radial i x * f x)) ^ 2) / 2 := by
  let G (i : Fin 3) (x : R3) := (D i f x + Z * (radial i x * f x)) ^ 2
  let T (i : Fin 3) (x : R3) := D i f x ^ 2
  let B (i : Fin 3) := D i (flux i f)
  have hG (i : Fin 3) : Integrable (G i) :=
    ((hf.kinetic i).add ((radial_lp hf.lp i).const_smul Z)).integrable_sq
  have hT (i : Fin 3) : Integrable (T i) := (hf.kinetic i).integrable_sq
  have hB (i : Fin 3) : Integrable (B i) := (flux_zero hf i).1
  have he (x : R3) (hx : x ≠ 0) :
      ∑ i, G i x = (∑ i, T i x) + Z * (∑ i, B i x) +
        Z ^ 2 * f x ^ 2 - 2 * Z * (f x ^ 2 / ‖x‖) := by
    have ha (i : Fin 3) : G i x = T i x + Z * B i x +
        (Z ^ 2 * f x ^ 2 + Z * (f x ^ 2 / ‖x‖)) * radial i x ^ 2 - Z * (f x ^ 2 / ‖x‖) := by
      unfold G B T
      rw [flux_deriv hf i hx]
      ring
    simp_rw [ha]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, radial_sum hx]
    norm_num
    ring
  have ht := integrable_finsetSum Finset.univ fun i _ => hT i
  have hb := integrable_finsetSum Finset.univ fun i _ => hB i
  have htb : Integrable (fun x => (∑ i, T i x) + Z * ∑ i, B i x) := ht.add (hb.const_mul Z)
  have hall : Integrable (fun x => (∑ i, T i x) + Z * (∑ i, B i x) + Z ^ 2 * f x ^ 2) :=
    htb.add (hf.lp.integrable_sq.const_mul _)
  have hz : (∫ x, ∑ i, B i x) = 0 := by
    rw [integral_finsetSum _ (fun i _ => hB i)]
    exact Finset.sum_eq_zero fun i _ => (flux_zero hf i).2
  have hv : (fun x => attraction Z x * f x ^ 2) = fun x => -Z * (f x ^ 2 / ‖x‖) := by
    funext x
    unfold attraction
    ring
  change energy (attraction Z) f + _ = (∑ i, ∫ x, G i x) / 2
  rw [← integral_finsetSum _ (fun i _ => hG i), integral_congr_ae (regular.mono he),
    integral_sub hall (hf.coulomb.const_mul _), integral_add htb (hf.lp.integrable_sq.const_mul _),
    integral_add ht (hb.const_mul _), integral_const_mul, hz,
    integral_finsetSum _ (fun i _ => hT i), integral_const_mul, integral_const_mul, energy, hv,
    integral_const_mul]
  unfold T
  ring

lemma orbital_sq (hZ : 0 < Z) (x : R3) :
    orbital Z x ^ 2 = hydrogenDensity Z 0 x := by
  rw [orbital, mul_pow, Real.sq_sqrt (by positivity), hydrogen, sq, ← Real.exp_add,
    hydrogenDensity, sub_zero]
  congr 2
  ring

lemma orbital_diff (Z : ℝ) (hx : x ≠ 0) : DifferentiableAt ℝ (orbital Z) x :=
  ((((norm_diff hx).const_mul Z).neg).exp).const_mul _

lemma D_orbital (Z : ℝ) (i : Fin 3) (hx : x ≠ 0) :
    D i (orbital Z) x = -Z * (radial i x * orbital Z x) := by
  have hd := ((((norm_diff hx).hasFDerivAt.const_mul Z).neg).exp).const_mul
    (Real.sqrt (Z ^ 3 / Real.pi))
  change HasFDerivAt (orbital Z) _ x at hd
  rw [D, hd.fderiv]
  simp only [smul_apply, neg_apply, smul_eq_mul]
  rw [← D_norm hx]
  unfold D orbital hydrogen
  simp only [Pi.neg_apply]
  ring

lemma orbital_trial (hZ : 0 < Z) : Trial (orbital Z) := by
  have hc : Continuous (orbital Z) := by
    unfold orbital hydrogen
    fun_prop
  have hl : MemLp (orbital Z) 2 := by
    rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable]
    simp_rw [orbital_sq hZ]
    exact integrable_hydrogenDensity hZ 0
  refine ⟨fun _ hx => orbital_diff Z hx, hl, fun i => ?_, ?_⟩
  · exact MemLp.ae_eq (regular.mono fun _ hx => (D_orbital Z i hx).symm)
      ((radial_lp hl i).const_smul (-Z))
  · have hh := integral_hydrogenDensity_div_dist hZ 0
    simp only [sub_zero] at hh
    simp_rw [orbital_sq hZ]
    exact Integrable.of_integral_ne_zero (hh.trans_ne hZ.ne')

/-- The normalized orbital attains the variational bound on the punctured domain. -/
theorem coulomb_inversion (hZ : 0 < Z) :
    Trial (orbital Z) ∧ (∫ x, orbital Z x ^ 2) = 1 ∧
      (∫ x, density (orbital Z) x) = 2 ∧
      energy (attraction Z) (orbital Z) = -(Z ^ 2 / 2) ∧
      ∀ g, Trial g → -(Z ^ 2 / 2) * (∫ x, g x ^ 2) ≤ energy (attraction Z) g := by
  have hm : (∫ x, orbital Z x ^ 2) = 1 := by
    simp_rw [orbital_sq hZ]
    exact integral_hydrogenDensity hZ 0
  refine ⟨orbital_trial hZ, hm, ?_, ?_, ?_⟩
  · unfold density
    rw [integral_const_mul, hm, mul_one]
  · have he := coulomb_transform Z (orbital_trial hZ)
    rw [hm, mul_one, Finset.sum_eq_zero, zero_div] at he
    · linarith
    · intro i _
      apply integral_eq_zero_of_ae
      filter_upwards [regular] with x hx
      rw [D_orbital Z i hx, neg_mul, neg_add_cancel, zero_pow (by decide : 2 ≠ 0)]
      rfl
  · intro g hg
    rw [neg_mul, neg_le_iff_add_nonneg, coulomb_transform Z hg]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
      (by norm_num)

private lemma second (Z : ℝ) (i : Fin 3) (hx : x ≠ 0) :
    D i (D i (orbital Z)) x = (Z ^ 2 * radial i x ^ 2 -
      Z * ((1 - radial i x ^ 2) / ‖x‖)) * orbital Z x := by
  have he : D i (orbital Z) =ᶠ[𝓝 x] fun y => -Z * (radial i y * orbital Z y) :=
    (eventually_ne_nhds hx).mono fun _ hy => D_orbital Z i hy
  rw [D, he.fderiv_eq, fderiv_const_mul ((radial_diff hx i).fun_mul (orbital_diff Z hx)),
    fderiv_fun_mul (radial_diff hx i) (orbital_diff Z hx)]
  simp only [smul_apply, add_apply, smul_eq_mul]
  change -Z * (radial i x * D i (orbital Z) x + orbital Z x * D i (radial i) x) = _
  rw [D_orbital Z i hx, D_radial hx]
  ring

/-- The density inversion has the Coulomb pole and the expected additive shift. -/
theorem inverse_off_nucleus (hZ : 0 < Z) (hx : x ≠ 0) :
    potential (orbital Z) x = attraction Z x + Z ^ 2 / 2 := by
  have hp : 0 < orbital Z x := by
    unfold orbital hydrogen
    positivity
  have he (i : Fin 3) : curvature (orbital Z) i x =
      Z ^ 2 * radial i x ^ 2 - Z * ((1 - radial i x ^ 2) / ‖x‖) := by
    rw [curvature, Pi.div_apply, second Z i hx, mul_div_cancel_right₀ _ hp.ne']
  unfold potential attraction
  simp_rw [he]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div,
    Finset.sum_sub_distrib, radial_sum hx]
  norm_num
  ring

end

end DFT.Continuum.General.Inversion.Cusp
