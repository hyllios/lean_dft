/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Miguel A. L. Marques
-/
import ForMathlib.Analysis.SturmLiouville.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Measures on the unit cube

* `cubeVolume d`: Lebesgue measure restricted to the open cube `(0, 1)^d`;
* `productVolume d`: the product of `d` copies of Lebesgue measure on `(0, 1)`.

They agree (`MeasureTheory.UnitCube` in `ForMathlib.Analysis.Sobolev.CubeTrace`); this file does
not import the trace theory.

* `productVolume_eq_Icc`, `integrable_productVolume`, `continuous_param`: integrals over the cube.
* `orthonormal_prod`, **`parseval_prod`**, `hasSum_sq_prod`: a family on `(0, 1)` that is
  orthonormal, resp. satisfies Parseval for continuous functions, gives a product family on the
  cube with the same property.
-/

namespace MeasureTheory.UnitCube

open Set SturmLiouville Filter Topology

/-- Lebesgue measure restricted to the open unit cube. -/
noncomputable abbrev cubeVolume (d : ℕ) : Measure (Fin d → ℝ) :=
  volume.restrict (univ.pi fun _ => Ioo (0 : ℝ) 1)

/-- The product of `d` copies of Lebesgue measure on `(0, 1)`. -/
noncomputable abbrev productVolume (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ => vol01

/-! ### Integrals over the cube -/

lemma mu1_eq_Icc : vol01 = volume.restrict (Icc (0 : ℝ) 1) :=
  Measure.restrict_congr_set Ioo_ae_eq_Icc

lemma productVolume_eq_Icc (d : ℕ) :
    productVolume d = volume.restrict (univ.pi fun _ : Fin d => Icc (0 : ℝ) 1) := by
  rw [volume_pi, Measure.restrict_pi_pi, productVolume, mu1_eq_Icc]

lemma isCompact_cubeIcc (d : ℕ) : IsCompact (univ.pi fun _ : Fin d => Icc (0 : ℝ) 1) :=
  isCompact_univ_pi fun _ => isCompact_Icc

lemma integrable_productVolume {d : ℕ} {F : (Fin d → ℝ) → ℝ} (hF : Continuous F) :
    Integrable F (productVolume d) := by
  rw [productVolume_eq_Icc]
  exact hF.continuousOn.integrableOn_compact (isCompact_cubeIcc d)

/-- A parametric integral over the cube is continuous. -/
lemma continuous_param {d : ℕ} {G : ℝ → (Fin d → ℝ) → ℝ} (hG : Continuous (Function.uncurry G)) :
    Continuous fun t => ∫ y, G t y ∂productVolume d := by
  rw [productVolume_eq_Icc]
  exact continuous_parametric_integral_of_continuous hG (isCompact_cubeIcc d)

/-! ### Product families -/

/-- **Orthonormality** of the products of an orthonormal family on `(0, 1)`. -/
lemma orthonormal_prod {b : ℕ → ℝ → ℝ}
    (hon : ∀ k l, ∫ t, b k t * b l t ∂vol01 = if k = l then 1 else 0) {d : ℕ}
    (m m' : Fin d → ℕ) :
    ∫ x, (∏ i, b (m i) (x i)) * (∏ i, b (m' i) (x i)) ∂productVolume d =
      if m = m' then 1 else 0 := by
  have e : (fun x : Fin d → ℝ => (∏ i, b (m i) (x i)) * (∏ i, b (m' i) (x i))) =
      fun x => ∏ j, (b (m j) (x j) * b (m' j) (x j)) := by
    funext x; simp only [Finset.prod_mul_distrib]
  rw [e, integral_fintype_prod_eq_prod (f := fun j t => b (m j) t * b (m' j) t)]
  simp only [hon]
  by_cases h : m = m'
  · subst h; simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

/-- **Tensor-product Parseval**: a family on `(0, 1)` satisfying Parseval for continuous
functions gives a product family satisfying Parseval for continuous functions on the cube. -/
theorem parseval_prod {b : ℕ → ℝ → ℝ} (hb : ∀ k, Continuous (b k))
    (h1 : ∀ {g : ℝ → ℝ}, Continuous g →
      ∑' k, ENNReal.ofReal ((∫ t, b k t * g t ∂vol01) ^ 2) =
        ∫⁻ t, ENNReal.ofReal (g t ^ 2) ∂vol01) :
    ∀ (d : ℕ) {f : (Fin d → ℝ) → ℝ}, Continuous f →
      ∑' m : Fin d → ℕ, ENNReal.ofReal ((∫ x, (∏ i, b (m i) (x i)) * f x ∂productVolume d) ^ 2) =
        ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂productVolume d := by
  have hP : ∀ {d : ℕ} (m : Fin d → ℕ), Continuous fun x : Fin d → ℝ => ∏ i, b (m i) (x i) :=
    fun m => continuous_finsetProd _ fun j _ => (hb (m j)).comp (continuous_apply j)
  intro d
  induction d with
  | zero =>
    intro f _
    have hpi : productVolume 0 = Measure.dirac (isEmptyElim : Fin 0 → ℝ) :=
      Measure.pi_of_empty _ _
    rw [hpi, tsum_fintype, Finset.univ_unique, Finset.sum_singleton, lintegral_dirac,
      integral_dirac]
    simp
  | succ d ih =>
    intro f hf
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    have hmp : MeasurePreserving e (productVolume (d + 1)) (vol01.prod (productVolume d)) :=
      measurePreserving_piFinSuccAbove (fun _ => vol01) 0
    have hsymm : ∀ p : ℝ × (Fin d → ℝ), e.symm p = Fin.cons p.1 p.2 := fun p => by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    set F : ℝ → (Fin d → ℝ) → ℝ := fun t y => f (Fin.cons t y)
    have hFc : Continuous (Function.uncurry F) :=
      hf.comp (Continuous.finCons (A := fun _ : Fin (d + 1) => ℝ) continuous_fst continuous_snd)
    have hFt : ∀ t, Continuous (F t) := fun t => hFc.comp (continuous_const.prodMk continuous_id)
    -- the coefficient functions
    set a : (Fin d → ℕ) → ℝ → ℝ := fun m t => ∫ y, (∏ i, b (m i) (y i)) * F t y ∂productVolume d
    have ha : ∀ m, Continuous (a m) := fun m =>
      continuous_param (G := fun t y => (∏ i, b (m i) (y i)) * F t y)
        (((hP m).comp continuous_snd).mul hFc)
    -- integrals over the cube as iterated integrals
    have hint : ∀ G : (Fin (d + 1) → ℝ) → ℝ, Continuous G →
        ∫ x, G x ∂productVolume (d + 1) = ∫ t, ∫ y, G (Fin.cons t y) ∂productVolume d ∂vol01 := by
      intro G hG
      rw [← hmp.symm.integral_comp' (f := e.symm) (g := G)]
      have hi : Integrable (fun p : ℝ × (Fin d → ℝ) => G (e.symm p))
          (vol01.prod (productVolume d)) :=
        (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).2 (integrable_productVolume hG)
      rw [integral_prod _ hi]
      simp only [hsymm]
    have hlint : ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂productVolume (d + 1) =
        ∫⁻ t, ∫⁻ y, ENNReal.ofReal (F t y ^ 2) ∂productVolume d ∂vol01 := by
      rw [← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding, lintegral_prod]
      · simp only [hsymm, F]
      · exact ((hf.measurable.comp e.symm.measurable).pow_const 2).ennreal_ofReal.aemeasurable
    rw [hlint]
    have hslice : ∀ t, ∫⁻ y, ENNReal.ofReal (F t y ^ 2) ∂productVolume d =
        ∑' m, ENNReal.ofReal ((a m t) ^ 2) := fun t => (ih (hFt t)).symm
    simp only [hslice]
    rw [lintegral_tsum (f := fun m t => ENNReal.ofReal (a m t ^ 2))
      fun m => ((ha m).measurable.pow_const 2).ennreal_ofReal.aemeasurable]
    have h1' : ∀ m, ∫⁻ t, ENNReal.ofReal ((a m t) ^ 2) ∂vol01 =
        ∑' k, ENNReal.ofReal ((∫ t, b k t * a m t ∂vol01) ^ 2) := fun m =>
      (h1 (ha m)).symm
    simp only [h1']
    -- reassemble the double sum
    have hcons : ∀ (k : ℕ) (m : Fin d → ℕ) (t : ℝ) (y : Fin d → ℝ),
        (∏ i, b ((Fin.cons k m : Fin (d + 1) → ℕ) i) ((Fin.cons t y : Fin (d + 1) → ℝ) i)) =
          b k t * ∏ i, b (m i) (y i) := fun k m t y => by
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have hcoef : ∀ k m, ∫ t, b k t * a m t ∂vol01 =
        ∫ x, (∏ i, b ((Fin.cons k m : Fin (d + 1) → ℕ) i) (x i)) * f x ∂productVolume (d + 1) := by
      intro k m
      rw [hint (fun x => (∏ i, b ((Fin.cons k m : Fin (d + 1) → ℕ) i) (x i)) * f x)
        ((hP _).mul hf)]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp only [a, hcons, ← integral_const_mul, F, mul_assoc]
    simp only [hcoef]
    set g : (Fin (d + 1) → ℕ) → ENNReal :=
      fun m => ENNReal.ofReal ((∫ x, (∏ i, b (m i) (x i)) * f x ∂productVolume (d + 1)) ^ 2)
    rw [tsum_comm, ← tsum_prod' (f := fun p : ℕ × (Fin d → ℕ) => g (Fin.cons p.1 p.2))]
    exact ((Fin.consEquiv (fun _ : Fin (d + 1) => ℕ)).tsum_eq g).symm

/-- **Parseval with real coefficients**: `Σ_m ⟨b_m, f⟩² = ∫ f²`, as a `HasSum`. -/
theorem hasSum_sq_prod {b : ℕ → ℝ → ℝ} (hb : ∀ k, Continuous (b k))
    (h1 : ∀ {g : ℝ → ℝ}, Continuous g →
      ∑' k, ENNReal.ofReal ((∫ t, b k t * g t ∂vol01) ^ 2) =
        ∫⁻ t, ENNReal.ofReal (g t ^ 2) ∂vol01)
    {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) :
    HasSum (fun m : Fin d → ℕ => (∫ x, (∏ i, b (m i) (x i)) * f x ∂productVolume d) ^ 2)
      (∫ x, f x * f x ∂productVolume d) := by
  set cf : (Fin d → ℕ) → ℝ := fun m => ∫ x, (∏ i, b (m i) (x i)) * f x ∂productVolume d
  have hP := parseval_prod hb h1 d hf
  have hI : ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂productVolume d =
      ENNReal.ofReal (∫ x, f x * f x ∂productVolume d) := by
    rw [ofReal_integral_eq_lintegral_ofReal (f := fun x => f x * f x)
      (integrable_productVolume (hf.mul hf)) (ae_of_all _ fun x => mul_self_nonneg _)]
    simp only [sq]
  rw [hI] at hP
  have hne : ∑' m, ENNReal.ofReal (cf m ^ 2) ≠ ⊤ := by
    simp only [cf]; rw [hP]; exact ENNReal.ofReal_ne_top
  have hs := ENNReal.summable_toReal hne
  have e : ∀ m, (ENNReal.ofReal (cf m ^ 2)).toReal = cf m ^ 2 := fun m =>
    ENNReal.toReal_ofReal (sq_nonneg _)
  simp only [e] at hs
  convert hs.hasSum using 1
  rw [← ENNReal.toReal_ofReal (integral_nonneg fun x => mul_self_nonneg (f x)), ← hP,
    ENNReal.tsum_toReal_eq fun m => ENNReal.ofReal_ne_top]
  congr 1; funext m; exact ENNReal.toReal_ofReal (sq_nonneg _)

end MeasureTheory.UnitCube
