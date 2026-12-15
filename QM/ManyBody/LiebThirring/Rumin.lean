/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.LiebThirring.LowModes

/-!
# Kinetic energy from exclusion by Rumin's layer argument

## Main results

* `Pauli.rumin` gives a dimension-dependent Lieb–Thirring inequality for a
  Hilbert-valued Fourier amplitude satisfying one-body exclusion.
-/

namespace QM.ManyBody.LiebThirring
open MeasureTheory FourierTransform Filter Set
open scoped ENNReal Real RealInnerProductSpace
noncomputable section

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma strip_eq (a b : ℝ) :
    strip a b = (Ioo 0 a).indicator (fun _ => b) := by
  ext t
  by_cases h : t ∈ Ioo (0 : ℝ) a
  · rw [indicator_of_mem h, strip, ite_eq_left h]
  rw [indicator_of_notMem h, strip, ite_eq_right h]

private lemma strip_integral {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    (∫ t, strip a b t) = a * b := by
  rw [strip_eq a b]
  rw [integral_indicator measurableSet_Ioo, setIntegral_const, Real.volume_real_Ioo,
    sub_zero, max_eq_left ha, smul_eq_mul]

private lemma strip_integrable (a b : ℝ) : Integrable (strip a b) := by
  rw [strip_eq a b]
  exact (integrable_indicator_iff measurableSet_Ioo).mpr
    (integrableOn_const (by simp : volume (Ioo 0 a) ≠ ∞))

private lemma strip_nonneg {b : ℝ} (hb : 0 ≤ b) (a t : ℝ) : 0 ≤ strip a b t := by
  unfold strip
  split <;> simp [hb]

private lemma meas {X : Type*} [MeasurableSpace X] {a b : X → ℝ} (ha : Measurable a)
    (hb : Measurable b) :
    Measurable (fun p : X × ℝ => strip (a p.1) (b p.1) p.2) := by
  unfold strip
  simp only [mem_Ioo]
  apply Measurable.ite _ (hb.comp measurable_fst) measurable_const
  exact (measurableSet_lt (measurable_const (a := (0 : ℝ))) measurable_snd).inter
    (measurableSet_lt measurable_snd (ha.comp measurable_fst))

private lemma transfer {a b c d : E → ℝ} (ha : Measurable a) (hb : Measurable b)
    (hc : Measurable c) (hd : Measurable d)
    (ha' : ∀ x, 0 ≤ a x) (hb' : ∀ x, 0 ≤ b x) (hc' : ∀ x, 0 ≤ c x) (hd' : ∀ x, 0 ≤ d x)
    (hi : Integrable b) (hj : Integrable (fun x => c x * d x))
    (hl : ∀ t, (∫ x, strip (a x) (b x) t) ≤ ∫ x, strip (c x) (d x) t) :
    Integrable (fun x => a x * b x) ∧ (∫ x, a x * b x) ≤ ∫ x, c x * d x := by
  let f (z : E × ℝ) := strip (a z.1) (b z.1) z.2
  let g (z : E × ℝ) := strip (c z.1) (d z.1) z.2
  have hfn (z : E × ℝ) : ‖f z‖ = f z := (Real.norm_of_nonneg (strip_nonneg (hb' z.1) (a z.1) z.2))
  have hgn (z : E × ℝ) : ‖g z‖ = g z := (Real.norm_of_nonneg (strip_nonneg (hd' z.1) (c z.1) z.2))
  have hg : Integrable g (volume.prod volume) := by
    refine (integrable_prod_iff (f := g) (meas hc hd).aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun x => strip_integrable (c x) (d x), ?_⟩
    simp only [hgn]
    simp only [g]
    simp_rw [fun x => strip_integral (hc' x) (d x)]
    exact hj
  have hf : Integrable f (volume.prod volume) := by
    refine (integrable_prod_iff' (f := f) (meas ha hb).aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact ae_of_all _ fun t => hi.mono_nonneg
        ((meas ha hb).comp (measurable_id.prodMk (measurable_const (a := t)))).aestronglyMeasurable
        (ae_of_all _ fun x => strip_nonneg (hb' x) (a x) t)
        (ae_of_all _ fun x => by
          change strip (a x) (b x) t ≤ b x
          unfold strip
          split <;> simp [hb' x])
    simp only [hfn]
    have hs : StronglyMeasurable (fun t => ∫ x, f (x, t)) :=
      (meas ha hb).stronglyMeasurable.integral_prod_left
    exact hg.integral_prod_right.mono_nonneg hs.aestronglyMeasurable
      (ae_of_all _ fun t => integral_nonneg fun x => strip_nonneg (hb' x) (a x) t)
      (ae_of_all _ hl)
  have he := integral_mono hf.integral_prod_right hg.integral_prod_right hl
  rw [← integral_prod_symm f hf, ← integral_prod_symm g hg, integral_prod f hf,
    integral_prod g hg] at he
  have hh := hf.integral_prod_left
  simp only [f, g] at he hh
  simp_rw [fun x => strip_integral (ha' x) (b x)] at he hh
  simp_rw [fun x => strip_integral (hc' x) (d x)] at he
  exact ⟨hh, he⟩

def constant (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :=
  1 / 4 * (4 * unitVolume E) ^ (-exponent E)

lemma constant_pos : 0 < constant E := by
  have := volume_pos (E := E)
  unfold constant
  positivity

theorem Pauli.rumin {F : Field E H} (h : Pauli F) (hd : 0 < Module.finrank ℝ E)
    (hi : Integrable (fun ξ => ‖ξ‖ ^ 2 * ‖F ξ‖ ^ 2)) :
    Integrable (fun x => rho F x ^ (1 + exponent E)) ∧
    constant E * (∫ x, rho F x ^ (1 + exponent E)) ≤ ∫ ξ, ‖ξ‖ ^ 2 * ‖F ξ‖ ^ 2 := by
  have hm : Measurable (rho F) := (Lp.stronglyMeasurable (𝓕 F)).norm.measurable.pow_const 2
  have hl : Measurable (level F) := by unfold level; fun_prop
  have hρ : Integrable (rho F) := (Lp.memLp (𝓕 F)).norm.integrable_sq
  have hv := volume_pos (E := E)
  have he (x : E) : level F x * (rho F x / 4) =
      constant E * rho F x ^ (1 + exponent E) := by
    have hn : 0 ≤ rho F x := sq_nonneg _
    have hp : 0 ≤ exponent E := by unfold exponent; positivity
    rw [level, constant, Real.rpow_add_of_nonneg hn zero_le_one hp, Real.rpow_one,
      Real.div_rpow hn (by positivity), Real.rpow_neg (by positivity)]
    ring
  obtain ⟨hu, hb⟩ := transfer hl (hm.div_const 4) (measurable_norm.pow_const 2)
    (Lp.stronglyMeasurable F |>.norm.measurable.pow_const 2)
    (fun x => by unfold level rho; positivity) (fun x => by unfold rho; positivity)
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) (hρ.div_const 4) hi (h.layer hd)
  simp_rw [he] at hu hb
  rw [integral_const_mul] at hb
  exact ⟨(integrable_const_mul_iff
    (isUnit_iff_ne_zero.mpr (constant_pos (E := E)).ne') _).mp hu, hb⟩

end
end QM.ManyBody.LiebThirring
