/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.General.Inversion.Transform
import DFT.Continuum.General.HK
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Uniqueness of the molecular inverse potential

Testing with bounded multiplicative variations of the generating orbital
allows singular competing potentials. Only the ground-state expectation
of the competing potential has to be absolutely integrable.

## Main results

* `represents_iff` identifies all representing potentials up to null sets.
-/

namespace DFT.Continuum.General.Inversion.Molecular

open MeasureTheory Filter QM.Schrodinger.Basis
noncomputable section

local notation "X" => EuclideanSpace ℝ (Fin 3)

variable {K : ℕ} {R : Fin K → X} {u f w g : X → ℝ} {E : ℝ}

private def vary (u g : X → ℝ) (s : ℝ) := u + s • (u * g)

private lemma moments (hi : Integrable (fun x => w x * u x ^ 2))
    (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun x => w x * (u x * (u * g) x)) ∧
    Integrable (fun x => w x * ((u * g) x * (u * g) x)) := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hg
  have hm := hi.mul_bdd hg.aestronglyMeasurable (.of_forall hC)
  constructor
  · simpa only [Pi.mul_apply, sq, mul_assoc] using hm
  · apply (hm.mul_bdd hg.aestronglyMeasurable (.of_forall hC)).congr
    filter_upwards with x
    simp only [Pi.mul_apply]
    ring

private lemma finite_vary (hi : Integrable (fun x => w x * u x ^ 2))
    (hg : Continuous g) (hc : HasCompactSupport g) (s : ℝ) :
    Integrable (fun x => w x * vary u g s x ^ 2) := by
  obtain ⟨hm, hh⟩ := moments hi hg hc
  apply ((hi.add (hm.const_mul (2 * s))).add (hh.const_mul (s ^ 2))).congr
  filter_upwards with x
  simp only [vary, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma d_vary (hu : Orbital R u) (hg : ContDiff ℝ 1 g) (s : ℝ)
    (i : Fin 3) {x : X} (hx : x ∉ Set.range R) :
    D i (vary u g s) x = D i u x + s * (u x * D i g x + D i u x * g x) := by
  have hd := hu.diff x hx
  have he := hg.differentiable one_ne_zero x
  simp only [vary, D, fderiv_add hd ((hd.mul he).const_smul s),
    fderiv_const_smul (hd.mul he), fderiv_mul hd he, add_apply, smul_apply, smul_eq_mul]
  ring

private lemma perturb (hu : Orbital R u) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (s : ℝ) : Trial R u (vary u g s) := by
  have htop : MemLp g ⊤ := hg.continuous.memLp_of_hasCompactSupport hc
  refine ⟨fun x hx => (hu.diff x hx).add (((hu.diff x hx).mul
    (hg.differentiable one_ne_zero x)).const_smul s),
    hu.lp.add ((show MemLp (u * g) 2 from hu.lp.mul htop).const_smul s),
    fun i => ?_, fun i => ?_, fun i => finite_vary (hu.trial.tail i) hg.continuous hc s⟩
  · have hd : MemLp (D i g) ⊤ :=
      (continuous_D hg i).memLp_of_hasCompactSupport (hc.fderiv_apply ℝ _)
    have h : MemLp (u * D i g + D i u * g) 2 := (hu.lp.mul hd).add ((hu.kinetic i).mul htop)
    apply ((hu.kinetic i).add (h.const_smul s)).ae_eq
    filter_upwards [regular R] with x hx
    exact (d_vary hu hg s i hx).symm
  · rw [vary, mul_add, mul_smul_comm, ← mul_assoc]
    exact (hu.trial.weighted i).add
      ((show MemLp (drift u i * u * g) 2 from (hu.trial.weighted i).mul htop).const_smul s)

private lemma variation_cost (hu : Orbital R u) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (s : ℝ) :
    energy (potential u) (vary u g s) = s ^ 2 * ((∑ i, ∫ x, (u x * D i g x) ^ 2) / 2) := by
  rw [ground_transform hu (perturb hu hg hc s), ← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [regular R] with x hx
  rw [d_vary hu hg s i hx, ← mul_pow]
  congr 1
  simp only [vary, drift, Pi.div_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
  have := (hu.pos x).ne'
  field_simp
  ring

private def residual (u w : X → ℝ) (E : ℝ) := fun x => w x - potential u x - E

private lemma compare_energy (hf : Trial R u f) (hw : Integrable (fun x => w x * f x ^ 2)) (E : ℝ) :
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

private lemma transfer (hu : Orbital R u) (hf : Ground R u w E f)
    (he : density f =ᵐ[volume] density u) : Ground R u w E u := by
  have hd : ∀ᵐ x, f x ^ 2 = u x ^ 2 := he.mono fun _ hx =>
    mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) hx
  have eq (a : X → ℝ) : (fun x => a x * f x ^ 2) =ᵐ[volume] fun x => a x * u x ^ 2 :=
    hd.mono fun _ hx => congrArg (_ * ·) hx
  have hi := hf.finite.congr (eq w)
  refine ⟨hu.trial, hu.mass, hi, le_antisymm ?_ ?_, hf.lower⟩
  · have h₁ := energy_nonneg hu hf.trial
    have h₂ := (density_inversion hu).1.attains
    have h₃ := hf.attains
    unfold energy at h₁ h₂ h₃ ⊢
    rw [integral_congr_ae (eq _)] at h₁ h₃
    linarith
  · simpa only [hu.mass, mul_one] using hf.lower u hu.trial hi

private lemma first_variation (hu : Orbital R u) (h : Ground R u w E u)
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    ∫ x, residual u w E x * (u x * (u * g) x) = 0 := by
  let r := residual u w E
  obtain ⟨hi, hq⟩ := compare_energy hu.trial h.finite E
  rw [h.attains, hu.mass, mul_one, sub_self, (density_inversion hu).1.attains,
    zero_add] at hq
  obtain ⟨hm, hh⟩ := moments hi hg.continuous hc
  have hm₀ : Integrable (fun x => r x * (u x * u x)) := by simpa [sq, r] using hi
  have hz : (∫ x, r x * (u x * u x)) = 0 := by simpa [sq, r] using hq.symm
  let c := (∑ i, ∫ x, (u x * D i g x) ^ 2) / 2
  have key (s : ℝ) : 0 ≤ (2 * ∫ x, r x * (u x * (u * g) x)) * s +
      (c + ∫ x, r x * ((u * g) x * (u * g) x)) * s ^ 2 := by
    have ht := perturb hu hg hc s
    have hfin := finite_vary h.finite hg.continuous hc s
    have hl := sub_nonneg.mpr (h.lower _ ht hfin)
    rw [(compare_energy ht hfin E).2, variation_cost hu hg hc] at hl
    have hexp := integral_expand hm₀ hm hh s
    rw [hz] at hexp
    change 0 ≤ s ^ 2 * c + ∫ x, r x * (u + s • (u * g)) x ^ 2 at hl
    simp_rw [sq ((u + s • (u * g)) _), hexp] at hl
    linarith only [hl]
  exact (mul_eq_zero.mp (QM.Finite.lin_coeff_zero key)).resolve_left (by norm_num)

/-- A competing ground-state potential is fixed almost everywhere by the density
and the orbital energy, without continuity assumptions on the potential. -/
theorem potential_unique (hu : Orbital R u) (hf : Ground R u w E f)
    (he : density f =ᵐ[volume] density u) : w =ᵐ[volume] fun x => potential u x + E := by
  have h := transfer hu hf he
  have hi := (compare_energy hu.trial h.finite E).1
  have hz : ∀ᵐ x, residual u w E x * u x ^ 2 = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.locallyIntegrable
    intro g hg hs
    rw [← first_variation hu h (hg.of_le (by simp)) hs]
    apply integral_congr_ae
    filter_upwards with x
    simp only [Pi.mul_apply, smul_eq_mul]
    ring
  filter_upwards [hz] with x hx
  have hzero := (mul_eq_zero.mp hx).resolve_right (pow_ne_zero _ (hu.pos x).ne')
  unfold residual at hzero
  linarith

/-- All representing potentials, including every energy shift and arbitrary
modifications on null sets. -/
theorem represents_iff (hu : Orbital R u) :
    (∃ f, Ground R u w E f ∧ density f =ᵐ[volume] density u) ↔
      w =ᵐ[volume] fun x => potential u x + E := by
  constructor
  · rintro ⟨f, hf, he⟩
    exact potential_unique hu hf he
  intro hw
  have hs {g : X → ℝ} (hg : Trial R u g) :
      Integrable (fun x => w x * g x ^ 2) ∧
      energy w g = energy (potential u) g + E * (∫ x, g x ^ 2) := by
    have he : (fun x => w x * g x ^ 2) =ᵐ[volume]
        fun x => potential u x * g x ^ 2 + E * g x ^ 2 := by
      filter_upwards [hw] with x hx
      rw [hx, add_mul]
    have hi := hg.lp.integrable_sq.const_mul E
    refine ⟨(hg.potential_integrable.add hi).congr he.symm, ?_⟩
    unfold energy
    rw [integral_congr_ae he, integral_add hg.potential_integrable hi,
      integral_const_mul, add_assoc]
  refine ⟨u, ⟨hu.trial, hu.mass, (hs hu.trial).1, ?_, ?_⟩, .rfl⟩
  · rw [(hs hu.trial).2, hu.mass, (density_inversion hu).1.attains, zero_add, mul_one]
  · intro g hg _
    rw [(hs hg).2]
    exact le_add_of_nonneg_left (energy_nonneg hu hg)

end

end DFT.Continuum.General.Inversion.Molecular
