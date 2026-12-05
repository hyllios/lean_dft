/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.GroundState.DualForm

/-!
# Inversion of positive Sobolev densities on the ring

For a positive orbital `u`, define the inverse potential by pairing `-u'` with
the derivative of `q/u`. This construction takes place in the periodic dual.

## Main results

* `sobolevPotential_apply` identifies the distribution as `b' + b²` for `b = u'/u`.
* `sobolev_groundStateTransform` evaluates its form on every complex periodic trial state.
-/

noncomputable section

namespace DFT.Continuum.Torus.GroundState

open DFT.Continuum.Line.GroundState MeasureTheory Set SturmLiouville Filter Topology
open scoped InnerProductSpace

/-- A real periodic Sobolev orbital separated from zero on the closed period. -/
structure PositiveProfile (u : ℝ → ℝ) : Prop where
  regular : H1N u
  trace_eq : u 1 = u 0
  lower : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Icc (0 : ℝ) 1, c ≤ u x

variable {u : ℝ → ℝ}

lemma PositiveProfile.pos (hu : PositiveProfile u) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 < u x :=
  let ⟨_, hc, h⟩ := hu.lower; hc.trans_le (h x hx)

lemma PositiveProfile.invH1 (hu : PositiveProfile u) : H1N fun x => (u x)⁻¹ :=
  let ⟨_, hc, h⟩ := hu.lower; h1N_inv hu.regular hc h

/-- Taking the square root of a positive periodic density preserves the real form domain. -/
theorem positiveProfile_sqrt {ρ : ℝ → ℝ} (hρ : PositiveProfile ρ) :
    PositiveProfile (fun x => Real.sqrt (ρ x)) := by
  obtain ⟨c, hc, h⟩ := hρ.lower
  refine ⟨(h1N_sqrtProf (n := 0) hρ.regular hc h).congr (fun x hx => ?_),
    congrArg Real.sqrt hρ.trace_eq, √c, Real.sqrt_pos.mpr hc,
    fun x hx => Real.sqrt_le_sqrt (h x hx)⟩
  simp [sqrtProf_eq hx]

/-- The potential `q ↦ -∫ u' (q/u)'` as a bounded functional on periodic test densities. -/
def sobolevPotential (hu : PositiveProfile u) : RingDual :=
  let du := dN hu.regular
  let r := toE hu.invH1
  LinearMap.mkContinuous
    { toFun := fun q => -inner ℝ du (dE2 q.val r).snd
      map_add' := fun x y => by simp [dE2_add_left, inner_add_right, add_comm]
      map_smul' := fun a x => by simp [dE2_smul_left, inner_smul_right] }
    (‖du‖ * ((1 + 2 * ‖evE‖) * ‖r‖)) fun q => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_neg, Real.norm_eq_abs]
      calc
        _ ≤ ‖du‖ * ‖(dE2 q.val r).snd‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖du‖ * ((1 + 2 * ‖evE‖) * ‖q.val‖ * ‖r‖) :=
          mul_le_mul_of_nonneg_left ((Line.GroundState.norm_snd_le _).trans (norm_dE2_le _ _))
            (norm_nonneg _)
        _ = _ := by change _ = _ * ‖q.val‖; ring

lemma sobolevPotential_pair (hu : PositiveProfile u) {q : ℝ → ℝ} (hq : H1N q) (ht : q 1 = q 0) :
    sobolevPotential hu (periodicRep hq ht) =
      -(∫ x, deriv u x * deriv (fun t => q t * (u t)⁻¹) x ∂vol01) := by
  change -inner ℝ (dN hu.regular) (dE2 (toE hq) (toE hu.invH1)).snd = _
  rw [← toE_mul_eq_dE2]
  exact congrArg Neg.neg (inner_dN hu.regular (hq.mul hu.invH1))

lemma ae_complex_deriv {f : ℝ → ℂ} (hf : PeriodicH1 f) :
    ∀ᵐ x ∂vol01, HasDerivAt f (deriv f x) x := by
  filter_upwards [ae_restrict_of_ae (ac_ae_deriv hf.ac), ae_restrict_mem measurableSet_Ioo]
    with x hd hx
  exact hd (by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hx)

/-- Distributional Riccati formula, with both terms integrable on a period. -/
theorem sobolevPotential_apply (hu : PositiveProfile u) {q : ℝ → ℝ} (hq : H1N q) (ht : q 1 = q 0) :
    let b := fun x => deriv u x / u x
    sobolevPotential hu (periodicRep hq ht) =
      -(∫ x, b x * deriv q x ∂vol01) + ∫ x, b x ^ 2 * q x ∂vol01 := by
  intro b
  let r := mulL (evE (toE hu.invH1)) (dN hu.regular)
  have hr : (r : ℝ → ℝ) =ᵐ[vol01] b := by
    filter_upwards [mulL_ae (evE (toE hu.invH1)) (dN hu.regular), dN_ae hu.regular,
      ae_restrict_mem measurableSet_Ioo] with x hm hd hx
    rw [show r x = _ from hm, hd, ext_evE (Ioo_subset_Icc_self hx),
      fnE_toE _ (Ioo_subset_Icc_self hx)]
    simp [b, div_eq_mul_inv, mul_comm]
  have hb := (Lp.memLp r).ae_eq hr
  have h1 : Integrable (fun x => b x * deriv q x) vol01 := hb.integrable_mul hq.memLp_deriv
  have h2 : Integrable (fun x => b x ^ 2 * q x) vol01 := by
    have hqmul := (Lp.memLp (mulL (evE (toE hq)) r)).integrable_mul hb
    refine hqmul.congr ?_
    filter_upwards [mulL_ae (evE (toE hq)) r, hr, ae_restrict_mem measurableSet_Ioo]
      with x hm he hx
    change (mulL (evE (toE hq)) r) x * b x = _
    simp only [hm, he, ext_evE (Ioo_subset_Icc_self hx), fnE_toE _ (Ioo_subset_Icc_self hx)]
    ring
  rw [sobolevPotential_pair, show ∀ a b : ℝ, -a + b = -(a - b) by intros; ring,
    ← integral_sub h1 h2]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_real_deriv hu.regular, ae_real_deriv hq, ae_restrict_mem measurableSet_Ioo]
    with x du dq hx
  have h0 := (hu.pos (Ioo_subset_Icc_self hx)).ne'
  rw [show deriv (fun t => q t * (u t)⁻¹) x = _ from (dq.fun_mul (du.inv h0)).deriv]
  dsimp [b]
  field_simp
  ring

/-- Kinetic plus distributional potential energy of a complex periodic orbital. -/
def dualEnergy (V : RingDual) {f : ℝ → ℂ} (hf : PeriodicH1 f) : ℝ :=
  (∫ x, ‖deriv f x‖ ^ 2 ∂vol01) + V (orbitalDensity hf)

/-- The energy is the weighted kinetic integral of the quotient by the positive orbital. -/
theorem sobolev_groundStateTransform (hu : PositiveProfile u) {f : ℝ → ℂ} (hf : PeriodicH1 f) :
    let g := fun t => (u t)⁻¹ • f t
    let R := fun t => u t ^ 2 * ‖deriv g t‖ ^ 2
    Integrable R vol01 ∧ dualEnergy (sobolevPotential hu) hf = ∫ x, R x ∂vol01 := by
  intro g R
  let q := fun t => ‖f t‖ * ‖f t‖
  have hq := (orbitalNormH1 hf).mul (orbitalNormH1 hf)
  have hi : Integrable (fun x => deriv u x * deriv (fun t => q t * (u t)⁻¹) x) vol01 :=
    hu.regular.memLp_deriv.integrable_mul (hq.mul hu.invH1).memLp_deriv
  have key : (fun x => ‖deriv f x‖ ^ 2 -
      deriv u x * deriv (fun t => q t * (u t)⁻¹) x) =ᵐ[vol01] R := by
    filter_upwards [ae_real_deriv hu.regular, ae_complex_deriv hf,
      ae_restrict_mem measurableSet_Ioo] with x du df hx
    have h0 := (hu.pos (Ioo_subset_Icc_self hx)).ne'
    have dq : HasDerivAt q (2 * inner ℝ (f x) (deriv f x)) x := by
      simpa only [q, ← pow_two] using df.norm_sq
    have dg := (du.inv h0).fun_smul df
    change _ = u x ^ 2 * ‖deriv g x‖ ^ 2
    rw [show deriv (fun t => q t * (u t)⁻¹) x = _ from (dq.fun_mul (du.inv h0)).deriv,
      show deriv g x = _ from dg.deriv, norm_add_sq_real]
    simp only [Pi.inv_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm (deriv f x) (f x), q]
    field_simp
    ring
  refine ⟨((kinetic_integrable hf).sub hi).congr key, ?_⟩
  rw [dualEnergy, orbitalDensity, sobolevPotential_pair, ← sub_eq_add_neg,
    ← integral_sub (kinetic_integrable hf) hi]
  exact integral_congr_ae key

end DFT.Continuum.Torus.GroundState
