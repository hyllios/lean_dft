/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import ForMathlib.Analysis.Fourier.TorusCoordinateTranslation

/-!
# Kinetic estimates for the total spin-summed marginal on the ring

## Main results

* `integral_totalDensity` integrates all coordinate marginals of a spinor.
* `sqrt_density_increments` bounds increments of their combined square root.
-/

noncomputable section

namespace QM.ManyBody.Torus.Ring

open MeasureTheory UnitAddTorus ForMathlib Filter

variable {n : ℕ} {S : Type*} [Fintype S]

private abbrev insertCoord (j : Fin (n + 1)) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => UnitAddCircle) j).symm

lemma insert_preserving (j : Fin (n + 1)) :
    MeasurePreserving (insertCoord j) (AddCircle.haarAddCircle.prod (torusMeasure (Fin n)))
      (torusMeasure (Fin (n + 1))) :=
  (measurePreserving_piFinSuccAbove (fun _ => AddCircle.haarAddCircle) j).symm _

private lemma insert_add (j : Fin (n + 1)) (x a : UnitAddCircle) (z : UnitAddTorus (Fin n)) :
    insertCoord j (x + a, z) = insertCoord j (x, z) + Pi.single j a := by
  change (j.insertNth (x + a) z : UnitAddTorus (Fin (n + 1))) =
    j.insertNth x z + (Pi.single j a : UnitAddTorus (Fin (n + 1)))
  funext k
  refine j.succAboveCases ?_ (fun i => ?_) k
  · simp
  · simp

/-- Integral of a scalar configuration observable over the other particle coordinates. -/
def coordMarginal (j : Fin (n + 1)) (F : UnitAddTorus (Fin (n + 1)) → ℝ)
    (x : UnitAddCircle) : ℝ := ∫ z, F (insertCoord j (x, z)) ∂torusMeasure (Fin n)

lemma coordMarginal_congr (j : Fin (n + 1)) {F G : UnitAddTorus (Fin (n + 1)) → ℝ}
    (h : F =ᵐ[torusMeasure _] G) :
    coordMarginal j F =ᵐ[AddCircle.haarAddCircle] coordMarginal j G := by
  have hh := (insert_preserving j).quasiMeasurePreserving.ae_eq_comp h
  exact (Measure.ae_ae_of_ae_prod hh).mono fun _ hx => integral_congr_ae hx

lemma coord_int (j : Fin (n + 1)) {F : UnitAddTorus (Fin (n + 1)) → ℝ}
    (hF : Integrable F (torusMeasure _)) :
    Integrable (coordMarginal j F) AddCircle.haarAddCircle ∧
    (∫ x, coordMarginal j F x ∂AddCircle.haarAddCircle) = ∫ y, F y ∂torusMeasure _ := by
  have hh := (insert_preserving j).integrable_comp_of_integrable hF
  exact ⟨hh.integral_prod_left,
    (integral_prod _ hh).symm.trans ((insert_preserving j).integral_comp' F)⟩

private abbrev sqNorm (u : TorusL2 (Fin (n + 1))) := fun y => ‖u y‖ ^ 2

/-- Total density, summed over all particle coordinates and spin configurations. -/
def totalDensity (ψ : S → TorusL2 (Fin (n + 1))) (x : UnitAddCircle) : ℝ :=
  ∑ p : Fin (n + 1) × S, coordMarginal p.1 (sqNorm (ψ p.2)) x

lemma totalDensity_nonneg (ψ : S → TorusL2 (Fin (n + 1))) (x : UnitAddCircle) :
    0 ≤ totalDensity ψ x := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

lemma integrable_totalDensity (ψ : S → TorusL2 (Fin (n + 1))) :
    Integrable (totalDensity ψ) AddCircle.haarAddCircle :=
  integrable_finsetSum _ fun p _ => (coord_int p.1 ((Lp.memLp (ψ p.2)).integrable_norm_pow
    (p := 2) two_ne_zero)).1

/-- The integrated total density counts each spin component once per particle. -/
theorem integral_totalDensity (ψ : S → TorusL2 (Fin (n + 1))) :
    (∫ x, totalDensity ψ x ∂AddCircle.haarAddCircle) = (n + 1 : ℕ) * ∑ s, ‖ψ s‖ ^ 2 := by
  unfold totalDensity
  rw [integral_finsetSum _ fun p _ => (coord_int p.1
    ((Lp.memLp (ψ p.2)).integrable_norm_pow (p := 2) two_ne_zero)).1]
  simp_rw [fun (p : Fin (n + 1) × S) => (coord_int p.1
    ((Lp.memLp (ψ p.2)).integrable_norm_pow (p := 2) two_ne_zero)).2, integral_sq_norm_torusL2]
  simp [Fintype.sum_prod_type]

private def sectionFn (j : Fin (n + 1)) (u : TorusL2 (Fin (n + 1)))
    (x : UnitAddCircle) (z : UnitAddTorus (Fin n)) := u (insertCoord j (x, z))

private lemma section_mem (j : Fin (n + 1)) (u : TorusL2 (Fin (n + 1))) :
    ∀ᵐ x ∂AddCircle.haarAddCircle, MemLp (sectionFn j u x) 2 (torusMeasure _) := by
  have hm := (Lp.memLp u).comp_measurePreserving (insert_preserving j)
  filter_upwards [hm.aestronglyMeasurable.prodMk_left,
    (hm.integrable_norm_pow (p := 2) two_ne_zero).prod_right_ae] with x h1 h2
  exact (memLp_two_iff_integrable_sq_norm h1).2 h2

private lemma section_norm {f : UnitAddTorus (Fin n) → ℂ} (hf : MemLp f 2 (torusMeasure _)) :
    ‖hf.toLp f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂torusMeasure _ := by
  rw [← integral_sq_norm_torusL2 (hf.toLp f)]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun _ h => congrArg (fun z : ℂ => ‖z‖ ^ 2) h)

private abbrev increment (u : TorusL2 (Fin (n + 1))) (j : Fin (n + 1)) (a : UnitAddCircle) :=
  fun y => ‖u (y + Pi.single j a) - u y‖ ^ 2

private lemma increment_int (u : TorusL2 (Fin (n + 1))) (j : Fin (n + 1)) (a : UnitAddCircle) :
    Integrable (increment u j a) (torusMeasure _) := by
  have h := (Lp.memLp u).comp_measurePreserving
    (measurePreserving_add_right (torusMeasure _) (Pi.single j a))
  exact (h.sub (Lp.memLp u)).integrable_norm_pow (p := 2) two_ne_zero

private lemma pointwise_increment (ψ : S → TorusL2 (Fin (n + 1))) (a : UnitAddCircle) :
    ∀ᵐ x ∂AddCircle.haarAddCircle,
      (√(totalDensity ψ (x + a)) - √(totalDensity ψ x)) ^ 2 ≤
        ∑ p : Fin (n + 1) × S, coordMarginal p.1 (increment (ψ p.2) p.1 a) x := by
  have sections : ∀ᵐ x ∂AddCircle.haarAddCircle, ∀ p : Fin (n + 1) × S,
      MemLp (sectionFn p.1 (ψ p.2) x) 2 (torusMeasure _) :=
    ae_all_iff.mpr fun p => section_mem p.1 (ψ p.2)
  filter_upwards [sections,
    (measurePreserving_add_right AddCircle.haarAddCircle a).quasiMeasurePreserving.ae sections]
    with x h0 h1
  -- Each square root is the norm of the vector of all coordinate and spin sections.
  let A : PiLp 2 (fun _ : Fin (n + 1) × S => TorusL2 (Fin n)) :=
    WithLp.toLp 2 fun p => (h1 p).toLp _
  let B : PiLp 2 (fun _ : Fin (n + 1) × S => TorusL2 (Fin n)) :=
    WithLp.toLp 2 fun p => (h0 p).toLp _
  have norm_id (t : UnitAddCircle) (ht : ∀ p : Fin (n + 1) × S,
      MemLp (sectionFn p.1 (ψ p.2) t) 2 (torusMeasure _)) :
      √(totalDensity ψ t) = ‖(WithLp.toLp 2 (fun p => (ht p).toLp _) :
        PiLp 2 (fun _ : Fin (n + 1) × S => TorusL2 (Fin n)))‖ := by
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

lemma sqrt_totalDensity_mem (ψ : S → TorusL2 (Fin (n + 1))) :
    MemLp (fun x => √(totalDensity ψ x)) 2 AddCircle.haarAddCircle :=
  (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable
    (integrable_totalDensity ψ).1)).2 (by
      simpa only [Real.sq_sqrt (totalDensity_nonneg ψ _)] using integrable_totalDensity ψ)

/-- The square-root marginal inherits the sum of the coordinate translation bounds. -/
theorem sqrt_density_increments (ψ : S → TorusL2 (Fin (n + 1)))
    (v : Fin (n + 1) → S → TorusL2 (Fin (n + 1)))
    (hv : ∀ j s, HasWeakDeriv j (ψ s) (v j s)) (h : ℝ) :
    (∫ x, (√(totalDensity ψ (x + (h : UnitAddCircle))) - √(totalDensity ψ x)) ^ 2
      ∂AddCircle.haarAddCircle) ≤ h ^ 2 * ∑ j, ∑ s, ‖v j s‖ ^ 2 := by
  have ht (p : Fin (n + 1) × S) := coord_int p.1 (increment_int (ψ p.2) p.1 (h : UnitAddCircle))
  have hi := integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (integrable_finsetSum _ fun p _ => (ht p).1) (pointwise_increment ψ (h : UnitAddCircle))
  rw [integral_finsetSum _ fun p _ => (ht p).1] at hi
  refine hi.trans ?_
  rw [← Fintype.sum_prod_type (fun p : Fin (n + 1) × S => ‖v p.1 p.2‖ ^ 2), Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ => (ht p).2.le.trans
    (coordinate_translation_bound p.1 (hv p.1 p.2) h)

end QM.ManyBody.Torus.Ring
