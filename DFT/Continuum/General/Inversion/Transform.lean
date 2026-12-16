/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.General.Inversion

/-!
# Variational inversion away from finitely many centres

Integration by parts ignores the exceptional coordinate lines through the
centres. The transform uses no derivative of a trial at a centre.

## Main results

* `ground_transform` factors the form on the punctured trial domain.
* `density_inversion` realizes the density with two opposite-spin electrons.
-/

namespace DFT.Continuum.General.Inversion.Molecular

open MeasureTheory Filter Set QM.Schrodinger.Basis
noncomputable section

local notation "X" => EuclideanSpace ℝ (Fin 3)

variable {K : ℕ} {R : Fin K → X} {u f w : X → ℝ}

/-- Positive normalized orbital, with classical derivatives off the centres. -/
structure Orbital (R : Fin K → X) (u : X → ℝ) : Prop where
  diff : ∀ x ∉ range R, DifferentiableAt ℝ u x
  second : ∀ i x, x ∉ range R → DifferentiableAt ℝ (D i u) x
  pos : ∀ x, 0 < u x
  mass : (∫ x, u x ^ 2) = 1
  lp : MemLp u 2
  kinetic : ∀ i, MemLp (D i u) 2
  tail : ∀ i, Integrable (fun x => u x * D i (D i u) x)

/-- Real trials for which all three terms in the completed square are finite. -/
structure Trial (R : Fin K → X) (u f : X → ℝ) : Prop where
  diff : ∀ x ∉ range R, DifferentiableAt ℝ f x
  lp : MemLp f 2
  kinetic : ∀ i, MemLp (D i f) 2
  weighted : ∀ i, MemLp (drift u i * f) 2
  tail : ∀ i, Integrable (fun x => curvature u i x * f x ^ 2)

/-- Variational ground orbital of the real one-particle form. -/
structure Ground (R : Fin K → X) (u w : X → ℝ) (E : ℝ) (f : X → ℝ) : Prop where
  trial : Trial R u f
  mass : (∫ x, f x ^ 2) = 1
  finite : Integrable (fun x => w x * f x ^ 2)
  attains : energy w f = E
  lower : ∀ g, Trial R u g → Integrable (fun x => w x * g x ^ 2) →
    E * (∫ x, g x ^ 2) ≤ energy w g

lemma regular (R : Fin K → X) : ∀ᵐ x, x ∉ range R := by
  simp only [ae_iff, not_not, ofPred_mem_eq, (finite_range R).measure_zero]

lemma Orbital.trial (hu : Orbital R u) : Trial R u u := by
  refine ⟨hu.diff, hu.lp, hu.kinetic, ?_, ?_⟩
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

lemma Trial.potential_integrable (hf : Trial R u f) :
    Integrable (fun x => potential u x * f x ^ 2) := by
  have h := (integrable_finsetSum Finset.univ fun i _ => hf.tail i).div_const 2
  simp only [potential, div_mul_eq_mul_div, Finset.sum_mul]
  exact h

lemma Orbital.drift_diff (hu : Orbital R u) (i : Fin 3) {x : X} (hx : x ∉ range R) :
    DifferentiableAt ℝ (drift u i) x := by
  simp only [drift, div_eq_mul_inv, Pi.mul_def, Pi.inv_def]
  exact (hu.second i x hx).mul ((hu.diff x hx).fun_inv (hu.pos x).ne')

lemma drift_deriv (hu : Orbital R u) (i : Fin 3) {x : X} (hx : x ∉ range R) :
    D i (drift u i) x = curvature u i x - drift u i x ^ 2 := by
  have he : drift u i * u = D i u := by
    ext y
    exact div_mul_cancel₀ _ (hu.pos y).ne'
  have h := fderiv_mul (hu.drift_diff i hx) (hu.diff x hx)
  rw [he] at h
  change D i (drift u i) x = fderiv ℝ (D i u) x (EuclideanSpace.basisFun (Fin 3) ℝ i) / u x - _
  rw [h]
  simp only [Pi.div_apply, add_apply, smul_apply, smul_eq_mul, drift, D]
  have := (hu.pos x).ne'
  field_simp
  ring

private lemma parts (i : Fin 3) (a b : X → ℝ)
    (ha : ∀ x ∉ range R, DifferentiableAt ℝ a x)
    (hb : ∀ x ∉ range R, DifferentiableAt ℝ b x)
    (h₁ : Integrable (D i a * b)) (h₂ : Integrable (a * D i b)) (h₀ : Integrable (a * b)) :
    (∫ x, a x * D i b x) = -∫ x, D i a x * b x := by
  classical
  obtain ⟨j, hji⟩ := exists_ne i
  let U := {x : X | ∀ k, x j ≠ R k j}
  let e := EuclideanSpace.single i (1 : ℝ)
  have hae : ∀ᵐ x ∂volume, x ∈ U := ae_all_iff.mpr fun k =>
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).quasiMeasurePreserving.ae
      (p := fun y => y j ≠ R k j)
      (Measure.ae_eval_ne (fun _ : Fin 3 => (volume : Measure ℝ)) j (R k j))
  have eq (g : X → ℝ) : U.indicator g =ᵐ[volume] g :=
    hae.mono fun _ hx => indicator_of_mem hx _
  have jet (g : X → ℝ) (hg : ∀ x ∉ range R, DifferentiableAt ℝ g x) (x : X) :
      HasLineDerivAt ℝ (U.indicator g) (U.indicator (D i g) x) x e := by
    have stay (t : ℝ) : x + t • e ∈ U ↔ x ∈ U := by simp [U, e, PiLp.add_apply, hji]
    by_cases h : x ∈ U
    · have hx : x ∉ range R := by rintro ⟨k, rfl⟩; exact h k rfl
      simpa [HasLineDerivAt, D, stay, h, e] using (hg x hx).hasFDerivAt.hasLineDerivAt e
    · simp [HasLineDerivAt, stay, h, indicator_of_notMem, hasDerivAt_const]
  have k := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) (μ := volume)
    (f := U.indicator a) (f' := U.indicator (D i a))
    (g := U.indicator b) (g' := U.indicator (D i b))
    (h₁.congr ((eq _).mul (eq _)).symm) (h₂.congr ((eq _).mul (eq _)).symm)
    (h₀.congr ((eq _).mul (eq _)).symm) (fun x _ => jet a ha x) (fun x _ => jet b hb x)
  exact (integral_congr_ae ((eq a).mul (eq (D i b))).symm).trans
    (k.trans (congrArg Neg.neg (integral_congr_ae ((eq (D i a)).mul (eq b)))))

private lemma partial_transform (hu : Orbital R u) (hf : Trial R u f) (i : Fin 3) :
    (∫ x, D i f x ^ 2) + (∫ x, curvature u i x * f x ^ 2) =
      ∫ x, (D i f x - drift u i x * f x) ^ 2 := by
  let a := drift u i
  let b := fun x => f x ^ 2
  have hb (x) (hx : x ∉ range R) : DifferentiableAt ℝ b x := (hf.diff x hx).pow 2
  have ha (x) (hx : x ∉ range R) : DifferentiableAt ℝ a x := hu.drift_diff i hx
  have h₁ : D i a * b =ᵐ[volume] fun x => curvature u i x * f x ^ 2 - (a x * f x) ^ 2 := by
    filter_upwards [regular R] with x hx
    simp only [Pi.mul_apply, b, a, drift_deriv hu i hx]
    ring
  have h₂ : a * D i b =ᵐ[volume] fun x => 2 * (a x * f x) * D i f x := by
    filter_upwards [regular R] with x hx
    simp only [Pi.mul_apply, b, D, sq, fderiv_fun_mul (hf.diff x hx)
      (hf.diff x hx), add_apply, smul_apply, smul_eq_mul]
    ring
  have h₀ : Integrable (a * b) := by
    simpa only [a, b, Pi.mul_def, sq, mul_assoc] using (hf.weighted i).integrable_mul hf.lp
  have hi : Integrable (fun x => (a x * f x) ^ 2) := (hf.weighted i).integrable_sq
  have hj : Integrable (fun x => 2 * (a x * f x) * D i f x) := by
    simpa only [a, Pi.mul_def, mul_assoc] using
      (((hf.weighted i).integrable_mul (hf.kinetic i)).const_mul 2)
  have he := parts i a b ha hb (((hf.tail i).sub hi).congr h₁.symm) (hj.congr h₂.symm) h₀
  change (∫ x, (a * D i b) x) = -∫ x, (D i a * b) x at he
  rw [integral_congr_ae h₁, integral_congr_ae h₂, integral_sub (hf.tail i) hi] at he
  have eq (x : X) : (D i f x - drift u i x * f x) ^ 2 =
      D i f x ^ 2 + (a x * f x) ^ 2 - 2 * (a x * f x) * D i f x := by unfold a; ring
  have ht := (hf.kinetic i).integrable_sq
  simp_rw [eq]
  have hti : Integrable (fun x => D i f x ^ 2 + (a x * f x) ^ 2) := ht.add hi
  rw [integral_sub hti hj, integral_add ht hi, he]
  ring

/-- Ground-state factorization for any finite set of exceptional points. -/
theorem ground_transform (hu : Orbital R u) (hf : Trial R u f) :
    energy (potential u) f = (∑ i, ∫ x, (D i f x - drift u i x * f x) ^ 2) / 2 := by
  simp only [energy, potential, div_mul_eq_mul_div, Finset.sum_mul]
  rw [integral_div, integral_finsetSum _ (fun i _ => hf.tail i), ← add_div,
    ← Finset.sum_add_distrib]
  exact congrArg (· / 2) (Finset.sum_congr rfl fun i _ => partial_transform hu hf i)

lemma energy_nonneg (hu : Orbital R u) (hf : Trial R u f) : 0 ≤ energy (potential u) f := by
  rw [ground_transform hu hf]
  exact div_nonneg (Finset.sum_nonneg fun i _ =>
    integral_nonneg fun _ => sq_nonneg _) (by norm_num)

/-- A doubly occupied cusped orbital realizes a density of mass two. -/
theorem density_inversion (hu : Orbital R u) :
    Ground R u (potential u) 0 u ∧ (∫ x, density u x) = 2 := by
  refine ⟨⟨hu.trial, hu.mass, hu.trial.potential_integrable, ?_, ?_⟩, ?_⟩
  · rw [ground_transform hu hu.trial]
    simp [drift, div_mul_cancel₀ _ (hu.pos _).ne']
  · intro g hg _
    rw [zero_mul]
    exact energy_nonneg hu hg
  · unfold density
    rw [integral_const_mul, hu.mass, mul_one]

end

end DFT.Continuum.General.Inversion.Molecular
