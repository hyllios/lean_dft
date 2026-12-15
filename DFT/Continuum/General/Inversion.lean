/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import QM.Schrodinger.Basis.Cartesian
import Mathlib.Tactic.LinearCombination

/-!
# Inversion of a doubly occupied Euclidean orbital

Real classical orbitals with explicit integrability conditions at infinity.
Atomic units are used, so the kinetic form has a factor one half.

## Main results

* `ground_transform` writes the orbital energy as a weighted gradient square.
* `energy_zero_iff` characterizes all zero modes.
* `density_inversion` realizes the density of two opposite-spin electrons.
-/

namespace DFT.Continuum.General.Inversion

open MeasureTheory Filter QM.Schrodinger.Basis
noncomputable section

variable {d : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

/-- Positive normalized generating orbital with integrable tails. -/
structure Orbital (u : X → ℝ) : Prop where
  smooth : ContDiff ℝ 2 u
  pos : ∀ x, 0 < u x
  mass : (∫ x, u x ^ 2) = 1
  kinetic : ∀ i, MemLp (D i u) 2
  tail : ∀ i, Integrable (fun x => u x * D i (D i u) x)

/-- Logarithmic derivative. -/
def drift (u : X → ℝ) (i : Fin d) := D i u / u

/-- Ratio of the second partial derivative to the orbital. -/
def curvature (u : X → ℝ) (i : Fin d) := D i (D i u) / u

/-- The potential with the ground eigenvalue set to zero. -/
def potential (u : X → ℝ) (x : X) := (∑ i, curvature u i x) / 2

/-- Classical form domain, including the tail conditions needed for the transform. -/
structure Trial (u f : X → ℝ) : Prop where
  smooth : ContDiff ℝ 1 f
  lp : MemLp f 2
  kinetic : ∀ i, MemLp (D i f) 2
  weighted : ∀ i, MemLp (drift u i * f) 2
  tail : ∀ i, Integrable (fun x => curvature u i x * f x ^ 2)

/-- One-electron energy form. -/
def energy (w f : X → ℝ) :=
  (∑ i, ∫ x, D i f x ^ 2) / 2 + ∫ x, w x * f x ^ 2

/-- Spin-summed density for two electrons occupying one orbital. -/
def density (f : X → ℝ) (x : X) := 2 * f x ^ 2

/-- A normalized minimizer at energy `E` with the variational bound
on all trials where the potential term is integrable. -/
structure Ground (u w : X → ℝ) (E : ℝ) (f : X → ℝ) : Prop where
  trial : Trial u f
  mass : (∫ x, f x ^ 2) = 1
  finite : Integrable (fun x => w x * f x ^ 2)
  attains : energy w f = E
  lower : ∀ g, Trial u g → Integrable (fun x => w x * g x ^ 2) →
    E * (∫ x, g x ^ 2) ≤ energy w g

variable {u f : EuclideanSpace ℝ (Fin d) → ℝ}

lemma Orbital.c1 (hu : Orbital u) : ContDiff ℝ 1 u := hu.smooth.of_le (by decide)

lemma Orbital.deriv (hu : Orbital u) (i : Fin d) : ContDiff ℝ 1 (D i u) :=
  (hu.smooth.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const

lemma Orbital.drift_c1 (hu : Orbital u) (i : Fin d) : ContDiff ℝ 1 (drift u i) :=
  (hu.deriv i).div hu.c1 fun x => (hu.pos x).ne'

lemma Orbital.trial (hu : Orbital u) : Trial u u := by
  refine ⟨hu.c1, ?_, hu.kinetic, ?_, ?_⟩
  · rw [memLp_two_iff_integrable_sq hu.smooth.continuous.aestronglyMeasurable]
    exact Integrable.of_integral_ne_zero (hu.mass ▸ one_ne_zero)
  · intro i
    have he : drift u i * u = D i u := by
      ext x
      exact div_mul_cancel₀ _ (hu.pos x).ne'
    rw [he]
    exact hu.kinetic i
  · intro i
    apply (hu.tail i).congr
    filter_upwards with x
    simp only [curvature, Pi.div_apply]
    have := (hu.pos x).ne'
    field_simp

lemma Orbital.continuous_curvature (hu : Orbital u) (i : Fin d) :
    Continuous (curvature u i) :=
  (continuous_D (hu.deriv i) i).div hu.smooth.continuous fun x => (hu.pos x).ne'

lemma Orbital.continuous_potential (hu : Orbital u) : Continuous (potential u) :=
  (continuous_finsetSum _ fun i _ => hu.continuous_curvature i).div_const _

lemma quotient (hu : Orbital u) (hf : ContDiff ℝ 1 f) (i : Fin d) (x : X) :
    u x * D i (f / u) x = D i f x - drift u i x * f x := by
  have he : u * (f / u) = f := by
    ext y
    exact mul_div_cancel₀ _ (hu.pos y).ne'
  have hg := hf.div hu.c1 fun y => (hu.pos y).ne'
  have h := fderiv_mul (hu.c1.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x)
  rw [he] at h
  simp only [D, h, add_apply, smul_apply,
    smul_eq_mul, drift, Pi.div_apply]
  ring

lemma drift_deriv (hu : Orbital u) (i : Fin d) (x : X) :
    D i (drift u i) x = curvature u i x - drift u i x ^ 2 := by
  have h := quotient hu (hu.deriv i) i x
  change u x * D i (drift u i) x = _ at h
  apply mul_left_cancel₀ (hu.pos x).ne'
  rw [h]
  simp only [drift, curvature, Pi.div_apply]
  have := (hu.pos x).ne'
  field_simp

private lemma sq_deriv (hf : Trial u f) (i : Fin d) (x : X) :
    D i (fun x => f x ^ 2) x = 2 * f x * D i f x := by
  simp only [D, sq, fderiv_fun_mul (hf.smooth.differentiable one_ne_zero x)
    (hf.smooth.differentiable one_ne_zero x), add_apply,
    smul_apply, smul_eq_mul]
  ring

private lemma parts (hu : Orbital u) (hf : Trial u f) (i : Fin d) :
    ∫ x, 2 * (drift u i x * f x) * D i f x =
      (∫ x, (drift u i x * f x) ^ 2) - ∫ x, curvature u i x * f x ^ 2 := by
  have he : (fun x => D i (drift u i) x * f x ^ 2) =
      fun x => curvature u i x * f x ^ 2 - (drift u i x * f x) ^ 2 := by
    funext x
    rw [drift_deriv hu]
    ring
  have hg : (fun x => drift u i x * D i (fun x => f x ^ 2) x) =
      fun x => 2 * (drift u i x * f x) * D i f x := by
    funext x
    rw [sq_deriv hf]
    ring
  have h₁ : Integrable (fun x => D i (drift u i) x * f x ^ 2) := by
    rw [he]
    exact (hf.tail i).sub (hf.weighted i).integrable_sq
  have h₂ : Integrable (fun x => drift u i x * D i (fun x => f x ^ 2) x) := by
    rw [hg]
    simpa only [Pi.mul_apply, ← mul_assoc, Pi.mul_def] using
      (((hf.weighted i).integrable_mul (hf.kinetic i)).const_mul 2)
  have h₃ : Integrable (fun x => drift u i x * f x ^ 2) := by
    simpa only [sq, ← mul_assoc, Pi.mul_def] using (hf.weighted i).integrable_mul hf.lp
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := drift u i) (g := fun x => f x ^ 2) (v := EuclideanSpace.basisFun (Fin d) ℝ i)
    h₁ h₂ h₃ (fun x _ => (hu.drift_c1 i).differentiable one_ne_zero x)
      (fun x _ => (hf.smooth.differentiable one_ne_zero x).pow 2)
  change (∫ x, drift u i x * D i (fun x => f x ^ 2) x) =
    -∫ x, D i (drift u i) x * f x ^ 2 at h
  have hi : Integrable (fun x => (drift u i x * f x) ^ 2) := (hf.weighted i).integrable_sq
  rw [hg, he, integral_sub (hf.tail i) hi, neg_sub] at h
  exact h

lemma Trial.potential_integrable (hf : Trial u f) :
    Integrable (fun x => potential u x * f x ^ 2) := by
  have h := (integrable_finsetSum Finset.univ fun i _ => hf.tail i).div_const 2
  simp only [potential, div_mul_eq_mul_div, Finset.sum_mul]
  exact h

private lemma partial_transform (hu : Orbital u) (hf : Trial u f) (i : Fin d) :
    (∫ x, D i f x ^ 2) + (∫ x, curvature u i x * f x ^ 2) =
      ∫ x, u x ^ 2 * D i (f / u) x ^ 2 := by
  have ha := (hf.kinetic i).integrable_sq
  have hb : Integrable (fun x => (drift u i x * f x) ^ 2) :=
    (hf.weighted i).integrable_sq
  have hc : Integrable (fun x => 2 * (drift u i x * f x) * D i f x) := by
    simpa only [Pi.mul_apply, ← mul_assoc, Pi.mul_def] using
      (((hf.weighted i).integrable_mul (hf.kinetic i)).const_mul 2)
  have he (x : X) : u x ^ 2 * D i (f / u) x ^ 2 =
      D i f x ^ 2 + (drift u i x * f x) ^ 2 - 2 * (drift u i x * f x) * D i f x := by
    rw [← mul_pow, quotient hu hf.smooth]
    ring
  simp_rw [he]
  have hab : Integrable (fun x => D i f x ^ 2 + (drift u i x * f x) ^ 2) := ha.add hb
  rw [integral_sub hab hc, integral_add ha hb, parts hu hf]
  ring

/-- The ground-state transform with the physical kinetic prefactor. -/
theorem ground_transform (hu : Orbital u) (hf : Trial u f) :
    energy (potential u) f = (∑ i, ∫ x, u x ^ 2 * D i (f / u) x ^ 2) / 2 := by
  simp only [energy, potential, div_mul_eq_mul_div, Finset.sum_mul]
  rw [integral_div, integral_finsetSum _ (fun i _ => hf.tail i), ← add_div,
    ← Finset.sum_add_distrib]
  exact congrArg (· / 2) (Finset.sum_congr rfl fun i _ => partial_transform hu hf i)

lemma energy_nonneg (hu : Orbital u) (hf : Trial u f) : 0 ≤ energy (potential u) f := by
  rw [ground_transform hu hf]
  exact div_nonneg (Finset.sum_nonneg fun i _ =>
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)

private lemma zero_ratio (hu : Orbital u) (hf : Trial u f)
    (he : energy (potential u) f = 0) : ∀ x, fderiv ℝ (f / u) x = 0 := by
  let R (i : Fin d) (x : X) := u x ^ 2 * D i (f / u) x ^ 2
  have hn (i : Fin d) : 0 ≤ R i := fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hi (i : Fin d) : Integrable (R i) := by
    apply ((hf.kinetic i).sub (hf.weighted i)).integrable_sq.congr
    filter_upwards with x
    simp only [R, ← mul_pow, quotient hu hf.smooth, Pi.sub_apply, Pi.mul_apply]
  have hc (i : Fin d) : Continuous (R i) :=
    (hu.smooth.continuous.pow 2).mul ((continuous_D
      (hf.smooth.div hu.c1 fun x => (hu.pos x).ne') i).pow 2)
  rw [ground_transform hu hf, div_eq_zero_iff] at he
  have hsum : ∑ i, ∫ x, R i x = 0 := he.resolve_right (by norm_num)
  intro x
  suffices hh : (fderiv ℝ (f / u) x).toLinearMap = 0 by
    exact ContinuousLinearMap.ext fun y => LinearMap.congr_fun hh y
  apply (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.ext
  intro i
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => integral_nonneg (hn j))).mp hsum i (Finset.mem_univ _)
  have hae := (integral_eq_zero_iff_of_nonneg (hn i) (hi i)).mp hzero
  have hz : R i = 0 := ((hc i).ae_eq_iff_eq volume continuous_zero).mp hae
  have hx : u x ^ 2 * D i (f / u) x ^ 2 = 0 := congrFun hz x
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_left (pow_ne_zero _ (hu.pos x).ne'))

/-- The zero eigenspace is the line spanned by the generating orbital. -/
theorem energy_zero_iff (hu : Orbital u) (hf : Trial u f) :
    energy (potential u) f = 0 ↔ ∃ c : ℝ, f = c • u := by
  constructor
  · intro he
    have hg := hf.smooth.div hu.c1 fun x => (hu.pos x).ne'
    refine ⟨(f / u) 0, ?_⟩
    funext x
    exact (div_eq_iff (hu.pos x).ne').mp (is_const_of_fderiv_eq_zero
      (hg.differentiable one_ne_zero) (zero_ratio hu hf he) x 0)
  · rintro ⟨c, rfl⟩
    have h : (c • u) / u = fun _ => c := by
      ext x
      exact mul_div_cancel_right₀ _ (hu.pos x).ne'
    rw [ground_transform hu hf, h]
    simp [D]

/-- The inverse potential realizes a doubly occupied ground orbital of mass two. -/
theorem density_inversion (hu : Orbital u) :
    Ground u (potential u) 0 u ∧ (∫ x, density u x) = 2 := by
  refine ⟨⟨hu.trial, hu.mass, hu.trial.potential_integrable, ?_, ?_⟩, ?_⟩
  · exact (energy_zero_iff hu hu.trial).mpr ⟨1, (one_smul ℝ u).symm⟩
  · intro g hg _
    rw [zero_mul]
    exact energy_nonneg hu hg
  · unfold density
    rw [integral_const_mul, hu.mass, mul_one]

end

end DFT.Continuum.General.Inversion
