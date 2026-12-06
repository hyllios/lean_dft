/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import ForMathlib.MeasureTheory.Function.WeightedDensity
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Kinetic estimates for a sum of particle marginals

The marginal positivity lemmas adapt the spinor nonvanishing argument from
Mihály A. Csirik's [pf_ucp](https://github.com/xyzw/pf_ucp).

## Main results

* `integral_totalDensity` integrates all coordinate marginals of a spinor.
* `totalDensity_pos_ae` passes almost-everywhere nonvanishing of the joint spinor to its density.
* `sqrt_density_increments` bounds increments of their combined square root.
-/

noncomputable section

namespace QM.ManyBody.Marginal

open MeasureTheory Filter

variable {n : ℕ} {S : Type*} [Fintype S]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]

/-- Product measure on particle configurations. -/
abbrev configMeasure (μ : Measure X) (m : ℕ) := Measure.pi fun _ : Fin m => μ

/-- Complex L² wavefunctions on particle configurations. -/
abbrev ConfigL2 (μ : Measure X) (m : ℕ) := Lp ℂ 2 (configMeasure μ m)

omit [SigmaFinite μ] in
private lemma integral_sq_norm {m : ℕ} (u : ConfigL2 μ m) :
    (∫ y, ‖u y‖ ^ 2 ∂configMeasure μ m) = ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq (x := u), L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private abbrev insertCoord (j : Fin (n + 1)) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) j).symm

lemma insert_preserving (j : Fin (n + 1)) :
    MeasurePreserving (insertCoord (X := X) j) (μ.prod (configMeasure μ n))
      (configMeasure μ (n + 1)) :=
  (measurePreserving_piFinSuccAbove (fun _ => μ) j).symm _

private lemma insert_add [AddCommGroup X] (j : Fin (n + 1)) (x a : X) (z : (Fin n → X)) :
    insertCoord (X := X) j (x + a, z) = insertCoord (X := X) j (x, z) + Pi.single j a := by
  change (j.insertNth (x + a) z : (Fin (n + 1) → X)) =
    j.insertNth x z + (Pi.single j a : (Fin (n + 1) → X))
  funext k
  refine j.succAboveCases ?_ (fun i => ?_) k
  · simp
  · simp

/-- Integral of a scalar configuration observable over the other particle coordinates. -/
def coordMarginal (j : Fin (n + 1)) (F : (Fin (n + 1) → X) → ℝ)
    (x : X) : ℝ := ∫ z, F (insertCoord (X := X) j (x, z)) ∂configMeasure μ n

lemma coordMarginal_congr (j : Fin (n + 1)) {F G : (Fin (n + 1) → X) → ℝ}
    (h : F =ᵐ[configMeasure μ _] G) :
    coordMarginal (μ := μ) j F =ᵐ[μ] coordMarginal (μ := μ) j G := by
  have hh := (insert_preserving (μ := μ) j).quasiMeasurePreserving.ae_eq_comp h
  exact (Measure.ae_ae_of_ae_prod hh).mono fun _ hx => integral_congr_ae hx

lemma coord_int (j : Fin (n + 1)) {F : (Fin (n + 1) → X) → ℝ}
    (hF : Integrable F (configMeasure μ _)) :
    Integrable (coordMarginal (μ := μ) j F) μ ∧
    (∫ x, coordMarginal (μ := μ) j F x ∂μ) = ∫ y, F y ∂configMeasure μ _ := by
  have hh := (insert_preserving (μ := μ) j).integrable_comp_of_integrable hF
  exact ⟨hh.integral_prod_left,
    (integral_prod _ hh).symm.trans ((insert_preserving (μ := μ) j).integral_comp' F)⟩

/-- Strict positivity passes through a particle marginal for nonzero spectator measure. -/
theorem coordMarginal_pos_ae [NeZero (configMeasure μ n)] (j : Fin (n + 1))
    {F : (Fin (n + 1) → X) → ℝ} (hint : Integrable F (configMeasure μ _))
    (hpos : ∀ᵐ y ∂configMeasure μ _, 0 < F y) :
    ∀ᵐ x ∂μ, 0 < coordMarginal (μ := μ) j F x := by
  have hp := insert_preserving (μ := μ) j
  filter_upwards [Measure.ae_ae_of_ae_prod (hp.quasiMeasurePreserving.ae hpos),
    (hp.integrable_comp_of_integrable hint).prod_right_ae] with x hx hi
  apply (integral_pos_iff_support_of_nonneg_ae (hx.mono fun _ h => h.le) hi).2
  change 0 < (configMeasure μ n) {z | F (insertCoord j (x, z)) ≠ 0}
  rw [measure_congr (ae_eq_univ.mpr (hx.mono fun _ h => h.ne'))]
  exact Measure.measure_univ_pos.mpr (NeZero.ne _)

private abbrev sqNorm (u : ConfigL2 μ (n + 1)) := fun y => ‖u y‖ ^ 2

/-- Total density, summed over all particle coordinates and spin configurations. -/
def totalDensity (ψ : S → ConfigL2 μ (n + 1)) (x : X) : ℝ :=
  ∑ p : Fin (n + 1) × S, coordMarginal (μ := μ) p.1 (sqNorm (ψ p.2)) x

omit [SigmaFinite μ] in
lemma totalDensity_nonneg (ψ : S → ConfigL2 μ (n + 1)) (x : X) :
    0 ≤ totalDensity ψ x := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

/-- If the joint spinor is nonzero almost everywhere, the total density is positive
almost everywhere. The nonzero spin component may depend on the configuration. -/
theorem totalDensity_pos_ae [NeZero (configMeasure μ n)] (ψ : S → ConfigL2 μ (n + 1))
    (hψ : ∀ᵐ y ∂configMeasure μ (n + 1), ∃ s, ψ s y ≠ 0) :
    ∀ᵐ x ∂μ, 0 < totalDensity ψ x := by
  let j : Fin (n + 1) := 0
  let F := fun y : Fin (n + 1) → X => ∑ s, ‖ψ s y‖ ^ 2
  have hint (s : S) : Integrable (sqNorm (ψ s)) (configMeasure μ (n + 1)) :=
    (Lp.memLp (ψ s)).integrable_norm_pow (p := 2) two_ne_zero
  have hf : Integrable F (configMeasure μ (n + 1)) := integrable_finsetSum _ (fun s _ => hint s)
  have hpos : ∀ᵐ y ∂configMeasure μ (n + 1), 0 < F y := hψ.mono fun y ⟨s, hs⟩ =>
    (sq_pos_of_pos (norm_pos_iff.mpr hs)).trans_le
      (Finset.single_le_sum (f := fun t => ‖ψ t y‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ s))
  have hs (s : S) := ((insert_preserving (μ := μ) j).integrable_comp_of_integrable (hint s)).prod_right_ae
  filter_upwards [coordMarginal_pos_ae j hf hpos, ae_all_iff.mpr hs] with x hx hsec
  unfold coordMarginal at hx
  change 0 < ∫ z, ∑ s, ‖ψ s (insertCoord j (x, z))‖ ^ 2 ∂configMeasure μ n at hx
  rw [integral_finsetSum (f := fun s z => ‖ψ s (insertCoord j (x, z))‖ ^ 2)
    Finset.univ (fun s _ => hsec s)] at hx
  unfold totalDensity
  rw [Fintype.sum_prod_type]
  exact hx.trans_le (Finset.single_le_sum (f := fun i : Fin (n + 1) =>
    ∑ s : S, coordMarginal (μ := μ) i (sqNorm (ψ s)) x)
    (fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ j))

lemma integrable_totalDensity (ψ : S → ConfigL2 μ (n + 1)) :
    Integrable (totalDensity ψ) μ :=
  integrable_finsetSum _ fun p _ => (coord_int p.1 ((Lp.memLp (ψ p.2)).integrable_norm_pow
    (p := 2) two_ne_zero)).1

/-- The integrated total density counts each spin component once per particle. -/
theorem integral_totalDensity (ψ : S → ConfigL2 μ (n + 1)) :
    (∫ x, totalDensity ψ x ∂μ) = (n + 1 : ℕ) * ∑ s, ‖ψ s‖ ^ 2 := by
  unfold totalDensity
  rw [integral_finsetSum _ fun p _ => (coord_int p.1
    ((Lp.memLp (ψ p.2)).integrable_norm_pow (p := 2) two_ne_zero)).1]
  simp_rw [fun (p : Fin (n + 1) × S) => (coord_int p.1
    ((Lp.memLp (ψ p.2)).integrable_norm_pow (p := 2) two_ne_zero)).2, integral_sq_norm]
  simp [Fintype.sum_prod_type]

private def sectionFn (j : Fin (n + 1)) (u : ConfigL2 μ (n + 1))
    (x : X) (z : (Fin n → X)) := u (insertCoord (X := X) j (x, z))

private lemma section_mem (j : Fin (n + 1)) (u : ConfigL2 μ (n + 1)) :
    ∀ᵐ x ∂μ, MemLp (sectionFn j u x) 2 (configMeasure μ _) := by
  have hm := (Lp.memLp u).comp_measurePreserving (insert_preserving (μ := μ) j)
  filter_upwards [hm.aestronglyMeasurable.prodMk_left,
    (hm.integrable_norm_pow (p := 2) two_ne_zero).prod_right_ae] with x h1 h2
  exact (memLp_two_iff_integrable_sq_norm h1).2 h2

omit [SigmaFinite μ] in
private lemma section_norm {f : (Fin n → X) → ℂ} (hf : MemLp f 2 (configMeasure μ _)) :
    ‖hf.toLp f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂configMeasure μ _ := by
  rw [← integral_sq_norm (hf.toLp f)]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun _ h => congrArg (fun z : ℂ => ‖z‖ ^ 2) h)

lemma sqrt_totalDensity_mem (ψ : S → ConfigL2 μ (n + 1)) :
    MemLp (fun x => √(totalDensity ψ x)) 2 μ := by
  have h := (memLp_one_iff_integrable.mpr (integrable_totalDensity ψ)).sqrt_of_nonneg
    (ae_of_all _ (totalDensity_nonneg ψ))
  norm_num [div_eq_mul_inv] at h
  exact h

variable [AddCommGroup X] [MeasurableAdd₂ X] [μ.IsAddLeftInvariant]

private abbrev increment (u : ConfigL2 μ (n + 1)) (j : Fin (n + 1)) (a : X) :=
  fun y => ‖u (y + Pi.single j a) - u y‖ ^ 2

private lemma increment_int (u : ConfigL2 μ (n + 1)) (j : Fin (n + 1)) (a : X) :
    Integrable (increment u j a) (configMeasure μ _) := by
  have h := (Lp.memLp u).comp_measurePreserving
    (measurePreserving_add_right (configMeasure μ _) (Pi.single j a))
  exact (h.sub (Lp.memLp u)).integrable_norm_pow (p := 2) two_ne_zero

private lemma pointwise_increment (ψ : S → ConfigL2 μ (n + 1)) (a : X) :
    ∀ᵐ x ∂μ,
      (√(totalDensity ψ (x + a)) - √(totalDensity ψ x)) ^ 2 ≤
        ∑ p : Fin (n + 1) × S, coordMarginal (μ := μ) p.1 (increment (ψ p.2) p.1 a) x := by
  have sections : ∀ᵐ x ∂μ, ∀ p : Fin (n + 1) × S,
      MemLp (sectionFn p.1 (ψ p.2) x) 2 (configMeasure μ _) :=
    ae_all_iff.mpr fun p => section_mem p.1 (ψ p.2)
  filter_upwards [sections,
    (measurePreserving_add_right μ a).quasiMeasurePreserving.ae sections]
    with x h0 h1
  -- Each square root is the norm of the vector of all coordinate and spin sections.
  let A : PiLp 2 (fun _ : Fin (n + 1) × S => ConfigL2 μ n) :=
    WithLp.toLp 2 fun p => (h1 p).toLp _
  let B : PiLp 2 (fun _ : Fin (n + 1) × S => ConfigL2 μ n) :=
    WithLp.toLp 2 fun p => (h0 p).toLp _
  have norm_id (t : X) (ht : ∀ p : Fin (n + 1) × S,
      MemLp (sectionFn p.1 (ψ p.2) t) 2 (configMeasure μ _)) :
      √(totalDensity ψ t) = ‖(WithLp.toLp 2 (fun p => (ht p).toLp _) :
        PiLp 2 (fun _ : Fin (n + 1) × S => ConfigL2 μ n))‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
    congr 1
    apply Finset.sum_congr rfl
    intro p _
    exact (section_norm (ht p)).symm
  rw [norm_id _ h1, norm_id _ h0]
  change (‖A‖ - ‖B‖) ^ 2 ≤ _
  calc
    _ ≤ ‖A - B‖ ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le A B) 2
    _ = _ := by
      rw [PiLp.norm_sq_eq_of_L2]
      apply Finset.sum_congr rfl
      intro p _
      change ‖(h1 p).toLp _ - (h0 p).toLp _‖ ^ 2 = _
      rw [← MemLp.toLp_sub, section_norm]
      apply integral_congr_ae
      exact ae_of_all _ fun z => by simp [sectionFn, increment, insert_add, Pi.sub_apply]

/-- The squared increment of the square-root density is bounded by the sum of the
squared increments obtained by moving each particle separately. -/
theorem sqrt_density_increments (ψ : S → ConfigL2 μ (n + 1)) (a : X) :
    (∫ x, (√(totalDensity ψ (x + a)) - √(totalDensity ψ x)) ^ 2 ∂μ) ≤
      ∑ p : Fin (n + 1) × S, ∫ y, ‖ψ p.2 (y + Pi.single p.1 a) - ψ p.2 y‖ ^ 2
        ∂configMeasure μ (n + 1) := by
  have ht (p : Fin (n + 1) × S) := coord_int p.1 (increment_int (ψ p.2) p.1 a)
  have hi := integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (integrable_finsetSum _ fun p _ => (ht p).1) (pointwise_increment ψ a)
  rwa [integral_finsetSum _ fun p _ => (ht p).1, Finset.sum_congr rfl (fun p _ => (ht p).2)] at hi

end QM.ManyBody.Marginal
