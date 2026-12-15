/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Square-integrable sections on a product space

## Main results

* `MeasureTheory.MemLp.exists_L2_sections` constructs a square-integrable
  field of L² sections with the given representatives almost everywhere.
-/

namespace MeasureTheory
open Set Filter
open scoped RealInnerProductSpace
noncomputable section

private lemma strong_of_dist {X H : Type*} [MeasurableSpace X] [MetricSpace H]
    [SecondCountableTopology H] {u : X → H} (h : ∀ v, Measurable (fun x => dist (u x) v)) :
    StronglyMeasurable u := by
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  apply Measurable.stronglyMeasurable
  apply measurable_of_isOpen
  intro s hs
  choose! r hr hu using Metric.isOpen_iff.mp hs
  obtain ⟨t, ht, hm, he⟩ := (HereditarilyLindelofSpace.isLindelof s).elim_nhds_subcover
    (fun x => Metric.ball x (r x)) (fun x hx => Metric.ball_mem_nhds x (hr x hx))
  have hh : s = ⋃ x ∈ t, Metric.ball x (r x) := he.antisymm
    (iUnion₂_subset fun x hx => hu x (hm x hx))
  rw [hh, preimage_iUnion₂]
  exact MeasurableSet.biUnion ht fun x _ => measurableSet_lt (h x) measurable_const

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]

omit [SigmaFinite ν] in
private lemma square (u : Lp ℂ 2 ν) : ‖u‖ ^ 2 = ∫ y, ‖u y‖ ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq (x := u), L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private lemma sections_strong [SecondCountableTopology (Lp ℂ 2 ν)] {f : X × Y → ℂ}
    (hf : StronglyMeasurable f) {u : X → Lp ℂ 2 ν}
    (hu : ∀ x, ∀ᵐ y ∂ν, u x y = f (x, y)) : StronglyMeasurable u := by
  apply strong_of_dist
  intro v
  have he : (fun x => dist (u x) v) =
      fun x => Real.sqrt (∫ y, ‖f (x, y) - v y‖ ^ 2 ∂ν) := by
    funext x
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), square]
    congr 1
    apply integral_congr_ae
    filter_upwards [hu x, Lp.coeFn_sub (u x) v] with y hy hz
    rw [hz, Pi.sub_apply, hy]
  rw [he]
  have hm : StronglyMeasurable (fun p : X × Y => ‖f p - v p.2‖ ^ 2) :=
    (hf.sub ((Lp.stronglyMeasurable v).comp_measurable measurable_snd)).norm.pow _
  exact hm.integral_prod_right'.measurable.sqrt

theorem MemLp.exists_L2_sections [SecondCountableTopology (Lp ℂ 2 ν)] {f : X × Y → ℂ}
    (h : MemLp f 2 (μ.prod ν)) (hf : StronglyMeasurable f) :
    ∃ U : Lp (Lp ℂ 2 ν) 2 μ, ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, U x y = f (x, y) := by
  classical
  have hi := h.norm.integrable_sq
  obtain ⟨s, hs, hm, hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hi.prod_right_ae)
  let g (p : X × Y) := if p.1 ∈ s then (0 : ℂ) else f p
  have hg : StronglyMeasurable g :=
    stronglyMeasurable_const.ite (hm.preimage measurable_fst) hf
  have hl (x : X) : MemLp (fun y => g (x, y)) 2 ν := by
    refine (memLp_two_iff_integrable_sq_norm
      (hg.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr ?_
    by_cases hx : x ∈ s
    · simp [g, hx]
    have h' : Integrable (fun y => ‖f (x, y)‖ ^ 2) ν := by
      by_contra hn
      exact hx (hs hn)
    simpa [g, hx] using h'
  let u (x : X) := (hl x).toLp _
  have hu (x : X) : ∀ᵐ y ∂ν, u x y = g (x, y) := (hl x).coeFn_toLp
  have he : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, u x y = f (x, y) := by
    filter_upwards [ae_iff.mpr (show μ {x | ¬ x ∉ s} = 0 by simpa using hz)] with x hx
    simpa [g, hx] using hu x
  have hp : MemLp u 2 μ := by
    refine (memLp_two_iff_integrable_sq_norm (sections_strong hg hu).aestronglyMeasurable).mpr ?_
    apply hi.integral_prod_left.congr
    filter_upwards [he] with x hx
    rw [square]
    exact integral_congr_ae (hx.mono fun y hy => by dsimp only; rw [hy])
  refine ⟨hp.toLp u, ?_⟩
  filter_upwards [hp.coeFn_toLp, he] with x hx he'
  rw [hx]
  exact he'

end
end MeasureTheory
