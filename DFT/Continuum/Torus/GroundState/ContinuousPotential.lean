/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.GroundState.OrbitalPositivity
import QM.ManyBody.Torus.Ring.GroundLimit

/-!
# Continuous potentials on the unit ring

## Main results

* `exists_classical_periodic_ground_orbital` upgrades a positive weak ground
  orbital to a normalized periodic classical solution on the real line.
* `continuous_potential_grid_limit` gives convergence of the discrete minimum
  and all minimizing densities with only the potential as input.
-/

noncomputable section

namespace DFT.Continuum.Torus.GroundState

open Filter Topology MeasureTheory Set Function SturmLiouville
open DFT.Continuum.Line.GroundState QM.ManyBody.Torus.Ring

variable {V F u : ℝ → ℝ} {E : ℝ}

private def potentialForm (hV : Continuous V) : RingDual :=
  (innerSL ℝ (toHL hV)).comp (JE.comp periodicSpace.subtypeL)

private theorem potential_pairing (hV : Continuous V) (p z : periodicSpace) :
    potentialForm hV (periodicProduct p z) =
      ∫ x, V x * (fnE p.val x * fnE z.val x) ∂vol01 := by
  change inner ℝ (toHL hV) (JE (periodicProduct p z).val) = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [toHL_ae hV, JE_ae (periodicProduct p z).val,
    ae_restrict_mem measurableSet_Ioo] with x hx hy hi
  rw [hx, hy, Real.inner_apply]
  exact congrArg (V x * ·) (fnE_dE2 _ _ (Ioo_subset_Icc_self hi))

private theorem weak_equation (hV : Continuous V) (p : periodicSpace)
    (he : ∀ z : periodicSpace, inner ℝ p.val.snd z.val.snd +
      potentialForm hV (periodicProduct p z) = E * inner ℝ (JE p.val) (JE z.val))
    (hF : ∀ x ∈ Icc (0 : ℝ) 1, F x = (V x - E) * fnE p.val x)
    (z : periodicSpace) :
    inner ℝ p.val.snd z.val.snd + (∫ x, F x * fnE z.val x ∂vol01) = 0 := by
  have h := he z
  rw [potential_pairing, inner_JE] at h
  have hi : Integrable (fun x => V x * (fnE p.val x * fnE z.val x)) vol01 := by
    have hc := hV.continuousOn.mul ((continuousOn_fnE p.val).mul (continuousOn_fnE z.val))
    exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hj : Integrable (fun x => E * (fnE p.val x * fnE z.val x)) vol01 :=
    (((h1N_fnE p.val).memLp.integrable_mul (h1N_fnE z.val).memLp).const_mul E)
  have heq : (∫ x, F x * fnE z.val x ∂vol01) =
      (∫ x, V x * (fnE p.val x * fnE z.val x) ∂vol01) -
        E * ∫ x, fnE p.val x * fnE z.val x ∂vol01 := by
    rw [← integral_const_mul, ← integral_sub hi hj]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    dsimp only
    rw [hF x (Ioo_subset_Icc_self hx)]
    ring
  rw [heq]
  linarith

private theorem mean_zero (p : periodicSpace)
    (hw : ∀ z : periodicSpace,
      inner ℝ p.val.snd z.val.snd + (∫ x, F x * fnE z.val x ∂vol01) = 0) :
    (∫ x in (0 : ℝ)..1, F x) = 0 := by
  have hz : ringOne.val.snd = 0 := by
    change dN (g := fun _ => 1) (h1N_of_C1 contDiff_const) = 0
    apply Lp.ext
    refine (dN_ae _).trans ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 vol01] with x hx
    rw [hx]
    simp
  have h := hw ringOne
  rw [hz, inner_zero_right, zero_add] at h
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine Eq.trans ?_ h
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  dsimp only
  rw [show fnE ringOne.val x = 1 from periodicRep_eval _ _ (Ioo_subset_Icc_self hx), mul_one]

private theorem periodic_integral (hF : Continuous F) (hp : Periodic F 1)
    (hz : (∫ x in (0 : ℝ)..1, F x) = 0) :
    Periodic (fun t => ∫ x in (0 : ℝ)..t, F x) 1 := by
  intro t
  simpa only [zero_add, hz, add_zero] using
    hp.intervalIntegral_add_eq_add 0 t (fun a b => hF.intervalIntegrable a b)

private theorem primitive_deriv (hF : Continuous F) (t : ℝ) :
    HasDerivAt (fun y => ∫ x in (0 : ℝ)..y, F x) (F t) t :=
  intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable _ _)
    hF.stronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt

/-- Integrate a zero-mean periodic forcing twice. Subtract the mean of the
first primitive so that the second primitive is periodic as well. -/
private theorem periodic_solution (hF : Continuous F) (hp : Periodic F 1)
    (hz : (∫ x in (0 : ℝ)..1, F x) = 0) (a : ℝ) :
    ∃ U : ℝ → ℝ, ContDiff ℝ 2 U ∧ Periodic U 1 ∧ Periodic (deriv U) 1 ∧
      U 0 = a ∧ deriv (deriv U) = F := by
  let G (t : ℝ) := ∫ x in (0 : ℝ)..t, F x
  have hdG (t) : HasDerivAt G (F t) t := primitive_deriv hF t
  have hcG : Continuous G := continuous_iff_continuousAt.mpr fun t => (hdG t).continuousAt
  let c := ∫ x in (0 : ℝ)..1, G x
  let g (t) := G t - c
  have hcg : Continuous g := hcG.sub continuous_const
  have hpg : Periodic g 1 := by
    intro t
    exact congrArg (· - c) (periodic_integral hF hp hz t)
  have hzg : (∫ x in (0 : ℝ)..1, g x) = 0 := by
    unfold g
    rw [intervalIntegral.integral_sub (hcG.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, one_smul]
    exact sub_self _
  let U (t : ℝ) := a + ∫ x in (0 : ℝ)..t, g x
  have hdU (t) : HasDerivAt U (g t) t := (primitive_deriv hcg t).const_add a
  have hU : deriv U = g := funext fun t => (hdU t).deriv
  have hg : deriv g = F := funext fun t => ((hdG t).sub_const c).deriv
  refine ⟨U, ?_, ?_, hU.symm ▸ hpg, by simp [U], by rw [hU, hg]⟩
  · apply (contDiff_succ_iff_deriv (n := 1)).mpr
    refine ⟨fun t => (hdU t).differentiableAt, by simp, ?_⟩
    rw [hU, contDiff_one_iff_deriv, hg]
    exact ⟨fun t => ((hdG t).sub_const c).differentiableAt, hF⟩
  · intro t
    exact congrArg (a + ·) (periodic_integral hcg hpg hzg t)

private theorem classical_pairing (hu : ContDiff ℝ 2 u) (hp : Periodic (deriv u) 1)
    (he : deriv (deriv u) = F) (z : periodicSpace) :
    inner ℝ (dN (h1N_of_C1 (hu.of_le (by decide)))) z.val.snd +
      (∫ x, F x * fnE z.val x ∂vol01) = 0 := by
  have hd : H1N (deriv u) := h1N_of_C1 hu.deriv'
  have hz := h1N_fnE z.val
  have h := hd.1.integral_deriv_mul_eq_sub hz.1
  have ht : deriv u 1 = deriv u 0 := by simpa using hp 0
  have hi : Integrable (fun x => deriv (deriv u) x * fnE z.val x) vol01 :=
    hd.memLp_deriv.integrable_mul hz.memLp
  have hj : Integrable (fun x => deriv u x * deriv (fnE z.val) x) vol01 :=
    hd.memLp.integrable_mul hz.memLp_deriv
  rw [ht, (periodic_iff _).mp z.prop, sub_self, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_add hi hj, he, add_comm] at h
  rw [← dN_fnE z.val, inner_dN]
  exact h

private theorem agrees_on_period (p : periodicSpace)
    (hw : ∀ z : periodicSpace,
      inner ℝ p.val.snd z.val.snd + (∫ x, F x * fnE z.val x ∂vol01) = 0)
    (hu : ContDiff ℝ 2 u) (hp : Periodic u 1) (hd : Periodic (deriv u) 1)
    (h0 : u 0 = p.val.fst) (he : deriv (deriv u) = F) :
    EqOn u (fnE p.val) (Icc 0 1) := by
  have hr : H1N u := h1N_of_C1 (hu.of_le (by decide))
  have ht : u 1 = u 0 := by simpa using hp 0
  let z := p - periodicRep hr ht
  have hs : p.val.snd = dN hr := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    change inner ℝ (p.val.snd - dN hr) z.val.snd = 0
    rw [inner_sub_left]
    have h := classical_pairing hu hd he z
    exact sub_eq_zero.mpr (add_right_cancel ((hw z).trans h.symm))
  intro t ht'
  change u t = p.val.fst + prim p.val.snd t
  rw [hs, ← h0]
  exact eq_toE hr ht'

private theorem periodic_fract {g : ℝ → ℝ} (hg : Periodic g 1) (x : ℝ) :
    g (Int.fract x) = g x := by
  simpa only [Int.fract, zsmul_eq_mul, mul_one] using hg.sub_zsmul_eq (x := x) ⌊x⌋

/-- Every continuous real potential of period one admits a positive, normalized,
classical periodic ground orbital. -/
theorem exists_classical_periodic_ground_orbital (hV : Continuous V) (hp : Periodic V 1) :
    ∃ (E : ℝ) (u : ℝ → ℝ), ContDiff ℝ 2 u ∧ Periodic u 1 ∧ (∀ x, 0 < u x) ∧
      (∫ x in (0 : ℝ)..1, u x ^ 2) = 1 ∧
      ∀ x, -deriv (deriv u) x + V x * u x = E * u x := by
  obtain ⟨E, p, hpos, hn, _, he⟩ := exists_positive_periodic_ground_orbital (potentialForm hV)
  let w (x : ℝ) := circleField p (x : UnitAddCircle)
  have hc : Continuous w := (circleField p).continuous.comp (AddCircle.continuous_mk' 1)
  have hw : Periodic w 1 := fun x => congrArg (circleField p) (AddCircle.coe_add_period 1 x)
  let F (x) := (V x - E) * w x
  have hF : Continuous F := (hV.sub continuous_const).mul hc
  have hper : Periodic F 1 := by
    intro x
    unfold F
    rw [hp x, hw x]
  have hweak := weak_equation (F := F) hV p he
    (fun x hx => congrArg ((V x - E) * ·) (circleField_eval p hx))
  obtain ⟨u, hu, hpu, hd, h0, hdu⟩ := periodic_solution hF hper (mean_zero p hweak) p.val.fst
  have hag := agrees_on_period p hweak hu hpu hd h0 hdu
  have hmem (x : ℝ) : Int.fract x ∈ Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have huw (x : ℝ) : u x = w x := by
    rw [← periodic_fract hpu x, ← periodic_fract hw x, hag (hmem x)]
    exact (circleField_eval p (hmem x)).symm
  refine ⟨E, u, hu, hpu, ?_, ?_, ?_⟩
  · intro x
    rw [← periodic_fract hpu x, hag (hmem x)]
    exact hpos.pos (hmem x)
  · rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine Eq.trans ?_ ((norm_JE_sq p.val).symm.trans (by rw [hn, one_pow]))
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx =>
      congrArg (· ^ 2) (hag (Ioo_subset_Icc_self hx))
  · intro x
    rw [hdu, huw x]
    unfold F
    ring

/-- The unit-ring ground energy and density limit for every continuous periodic
potential, uniformly over all complex minimizers and all sites. -/
theorem continuous_potential_grid_limit (hV : Continuous V) (hp : Periodic V 1) :
    ∃ (E : ℝ) (u : ℝ → ℝ), ContDiff ℝ 2 u ∧ Periodic u 1 ∧ (∀ x, 0 < u x) ∧
      (∫ x in (0 : ℝ)..1, u x ^ 2) = 1 ∧
      (∀ x, -deriv (deriv u) x + V x * u x = E * u x) ∧
      (∀ m : ℕ, 0 < m → ∃ f : Fin m → ℂ, GridGround V f) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ m : ℕ in atTop, ∀ f : Fin m → ℂ, GridGround V f →
        |gridEnergy V f - E| < ε ∧ ∀ j, |‖f j‖ ^ 2 - u (site j) ^ 2| < ε := by
  obtain ⟨E, u, hu, hper, hpos, hn, he⟩ := exists_classical_periodic_ground_orbital hV hp
  exact ⟨E, u, hu, hper, hpos, hn, he, grid_ground_limit hV hp hu hper hpos hn he⟩

end DFT.Continuum.Torus.GroundState
