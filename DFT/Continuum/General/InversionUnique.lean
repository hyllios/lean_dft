/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.General.Inversion
import DFT.Continuum.General.HK
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Uniqueness of the two-electron inverse potential

The starting point is the variational bound, with no eigenvalue equation
assumed for the competing potential.

## Main results

* `potential_unique` recovers the potential from the doubly occupied density
  up to the ground energy.
* `represents_iff` characterizes all continuous representing potentials.
-/

namespace DFT.Continuum.General.Inversion

open MeasureTheory Filter QM.Schrodinger.Basis
noncomputable section

variable {d : ℕ} {u f w g : EuclideanSpace ℝ (Fin d) → ℝ} {E : ℝ}
local notation "X" => EuclideanSpace ℝ (Fin d)

private lemma cross (hw : Continuous w) (hu : Continuous u) (hg : Continuous g)
    (hc : HasCompactSupport g) : Integrable (fun x => w x * (u x * g x)) :=
  (hw.mul (hu.mul hg)).integrable_of_hasCompactSupport
    (show HasCompactSupport (w * (u * g)) from hc.mul_left.mul_left)

private lemma compact_trial (hu : Orbital u) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    Trial u g := by
  refine ⟨hg, hg.continuous.memLp_of_hasCompactSupport hc, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · exact (continuous_D hg i).memLp_of_hasCompactSupport (hc.fderiv_apply ℝ _)
  · exact ((hu.drift_c1 i).continuous.mul hg.continuous).memLp_of_hasCompactSupport hc.mul_left
  · simp only [sq]
    exact cross (hu.continuous_curvature i) hg.continuous hg.continuous hc

private lemma finite_perturbation (hu : Orbital u) (hw : Continuous w)
    (hi : Integrable (fun x => w x * u x ^ 2)) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (s : ℝ) :
    Integrable (fun x => w x * (u + s • g) x ^ 2) := by
  have hm := cross hw hu.smooth.continuous hg.continuous hc
  have hh := cross hw hg.continuous hg.continuous hc
  apply ((hi.add (hm.const_mul (2 * s))).add (hh.const_mul (s ^ 2))).congr
  filter_upwards with x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma perturb (hu : Orbital u) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (s : ℝ) : Trial u (u + s • g) := by
  have ht := compact_trial hu hg hc
  refine ⟨hu.c1.add (contDiff_const.smul hg), hu.trial.lp.add (ht.lp.const_smul s),
    fun i => ?_, fun i => ?_, fun i => ?_⟩
  · have he : D i (u + s • g) = D i u + s • D i g := by
      funext x
      have hd := hg.differentiable one_ne_zero x
      rw [D, fderiv_add (hu.c1.differentiable one_ne_zero x) (hd.const_smul s),
        fderiv_const_smul hd]
      rfl
    rw [he]
    exact (hu.kinetic i).add ((ht.kinetic i).const_smul s)
  · rw [mul_add, mul_smul_comm]
    exact (hu.trial.weighted i).add ((ht.weighted i).const_smul s)
  · exact finite_perturbation hu (hu.continuous_curvature i) (hu.trial.tail i) hg hc s

private lemma transformed_perturbation (hu : Orbital u)
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (s : ℝ) :
    energy (potential u) (u + s • g) = s ^ 2 * energy (potential u) g := by
  have hh : (u + s • g) / u = (fun _ => (1 : ℝ)) + s • (g / u) := by
    funext x
    simp only [Pi.div_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := (hu.pos x).ne'
    field_simp
  have he (i : Fin d) (x : X) : D i ((u + s • g) / u) x = s * D i (g / u) x := by
    have hd := (hg.div hu.c1 fun y => (hu.pos y).ne').differentiable one_ne_zero x
    rw [hh, D, fderiv_add (differentiableAt_const _) (hd.const_smul s),
      fderiv_const_smul hd, fderiv_fun_const, Pi.zero_apply, zero_add]
    rfl
  rw [ground_transform hu (perturb hu hg hc s), ground_transform hu (compact_trial hu hg hc),
    ← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [he]
  ring

private def residual (u w : X → ℝ) (E : ℝ) := fun x => w x - potential u x - E

private lemma compare_energy (hf : Trial u f) (hw : Integrable (fun x => w x * f x ^ 2)) (E : ℝ) :
    Integrable (fun x => residual u w E x * f x ^ 2) ∧
    energy w f - E * (∫ x, f x ^ 2) =
      energy (potential u) f + ∫ x, residual u w E x * f x ^ 2 := by
  have hi := hf.potential_integrable
  have hm := hf.lp.integrable_sq.const_mul E
  have hd : Integrable (fun x => w x * f x ^ 2 - potential u x * f x ^ 2) := hw.sub hi
  simp only [residual, sub_mul]
  refine ⟨hd.sub hm, ?_⟩
  rw [integral_sub hd hm, integral_sub hw hi, integral_const_mul, energy, energy]
  ring

-- Equality of densities transfers minimality to the positive orbital.
private lemma transfer (hu : Orbital u) (hf : Ground u w E f) (he : density f = density u) :
    Ground u w E u := by
  have hd (x : X) : f x ^ 2 = u x ^ 2 :=
    mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) (congrFun he x)
  have hi := hf.finite
  simp_rw [hd] at hi
  refine ⟨hu.trial, hu.mass, hi, le_antisymm ?_ ?_, hf.lower⟩
  · have h₁ := energy_nonneg hu hf.trial
    have h₂ := (density_inversion hu).1.attains
    have h₃ := hf.attains
    unfold energy at h₁ h₂ h₃ ⊢
    simp_rw [hd] at h₁ h₃
    linarith
  · simpa only [hu.mass, mul_one] using hf.lower u hu.trial hi

private lemma first_variation (hu : Orbital u) (hw : Continuous w)
    (h : Ground u w E u) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    ∫ x, residual u w E x * (u x * g x) = 0 := by
  let r := residual u w E
  have hr : Continuous r := (hw.sub hu.continuous_potential).sub continuous_const
  obtain ⟨hi, hq⟩ := compare_energy hu.trial h.finite E
  rw [h.attains, hu.mass, mul_one, sub_self, (density_inversion hu).1.attains,
    zero_add] at hq
  have hm := cross hr hu.smooth.continuous hg.continuous hc
  have hh := cross hr hg.continuous hg.continuous hc
  have hm₀ : Integrable (fun x => r x * (u x * u x)) := by simpa [sq, r] using hi
  have hz : (∫ x, r x * (u x * u x)) = 0 := by simpa [sq, r] using hq.symm
  have key (s : ℝ) : 0 ≤ (2 * ∫ x, r x * (u x * g x)) * s +
      (energy (potential u) g + ∫ x, r x * (g x * g x)) * s ^ 2 := by
    have ht := perturb hu hg hc s
    have hfin := finite_perturbation hu hw h.finite hg hc s
    have hl := sub_nonneg.mpr (h.lower _ ht hfin)
    rw [(compare_energy ht hfin E).2, transformed_perturbation hu hg hc] at hl
    have hexp := integral_expand hm₀ hm hh s
    rw [hz] at hexp
    change 0 ≤ s ^ 2 * energy (potential u) g + ∫ x, r x * (u + s • g) x ^ 2 at hl
    simp_rw [sq ((u + s • g) _), hexp] at hl
    linarith only [hl]
  exact (mul_eq_zero.mp (QM.Finite.lin_coeff_zero key)).resolve_left (by norm_num)

/-- A continuous potential with the same doubly occupied ground density
agrees pointwise with the inverse potential plus its ground energy. -/
theorem potential_unique (hu : Orbital u) (hw : Continuous w) (hf : Ground u w E f)
    (he : density f = density u) : w = fun x => potential u x + E := by
  have h := transfer hu hf he
  let F := fun x => residual u w E x * u x
  have hc : Continuous F :=
    ((hw.sub hu.continuous_potential).sub continuous_const).mul hu.smooth.continuous
  have hz : F = 0 := by
    apply (hc.ae_eq_iff_eq volume continuous_zero).mp
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hc.locallyIntegrable
    intro g hg hs
    rw [← first_variation hu hw h (hg.of_le (by simp)) hs]
    apply integral_congr_ae
    filter_upwards with x
    simp only [F, smul_eq_mul]
    ring
  funext x
  have hx : (w x - potential u x - E) * u x = 0 := congrFun hz x
  linarith [(mul_eq_zero.mp hx).resolve_right (hu.pos x).ne']

/-- For a fixed orbital energy the inverse is unique. All constant shifts occur. -/
theorem represents_iff (hu : Orbital u) (hw : Continuous w) :
    (∃ f, Ground u w E f ∧ density f = density u) ↔ w = fun x => potential u x + E := by
  constructor
  · rintro ⟨f, hf, he⟩
    exact potential_unique hu hw hf he
  rintro rfl
  have hi {g : X → ℝ} (hg : Trial u g) :
      Integrable (fun x => (potential u x + E) * g x ^ 2) := by
    simp only [add_mul]
    exact hg.potential_integrable.add (hg.lp.integrable_sq.const_mul E)
  have hs {g : X → ℝ} (hg : Trial u g) :
      energy (fun x => potential u x + E) g =
        energy (potential u) g + E * (∫ x, g x ^ 2) := by
    simp only [energy, add_mul]
    rw [integral_add hg.potential_integrable (hg.lp.integrable_sq.const_mul E),
      integral_const_mul, add_assoc]
  refine ⟨u, ⟨hu.trial, hu.mass, hi hu.trial, ?_, ?_⟩, rfl⟩
  · rw [hs hu.trial, hu.mass, (density_inversion hu).1.attains, zero_add, mul_one]
  · intro g hg _
    rw [hs hg]
    exact le_add_of_nonneg_left (energy_nonneg hu hg)

end

end DFT.Continuum.General.Inversion
