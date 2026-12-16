/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Continuum.Torus.Grid.Inverse.Search

/-!
# Weak-star limits of representing potentials

Compare with a recovery sequence for each competing density.
The uniform norm bound permits replacing both moving densities
in the field pairing by their limits.

## Main results

* `cluster_support` identifies every cluster point as a continuum support.
* `exists_support` obtains one by weak-star compactness.
-/

namespace DFT.Continuum.Torus.Grid.Inverse

noncomputable section
open Filter Topology
open scoped ENNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {A : ℕ → X → ℝ≥0∞} {F : X → ℝ≥0∞}
variable {r : ℕ → X} {ρ : X} {v : ℕ → WeakDual ℝ X} {ε : ℕ → ℝ} {C : ℝ}

variable (h : Approximation A F) (hr : Tendsto r atTop (𝓝 ρ)) (hf : F ρ ≠ ∞)
    (hb : ∀ b, ‖(v b).toStrongDual‖ ≤ C) (he : Tendsto ε atTop (𝓝 0))
    (hv : ∀ b, Fit (A b) (r b) (v b) (ε b))
include h hr hf hb he hv

theorem cluster_support {w : WeakDual ℝ X} (hw : MapClusterPt w atTop v) :
    Fit F ρ w 0 := by
  refine ⟨hf,fun σ hσ => ?_⟩
  have ht := cost_limit h hr hf hb he hv
  obtain ⟨s,hs,hs'⟩ := h.recover σ
  have hz := (hr.sub hs).const_sub (ρ-σ)
  rw [sub_self] at hz
  have hu := ((((ENNReal.tendsto_toReal hσ).comp hs').add he).sub
    ((ENNReal.tendsto_toReal hf).comp ht)).add (hz.norm.const_mul C)
  rw [norm_zero,mul_zero,add_zero,add_zero] at hu
  rw [add_zero,add_comm,← le_sub_iff_add_le]
  by_contra! hlt
  obtain ⟨a,ha,ha'⟩ := exists_between hlt
  have hw' : ∃ᶠ b in atTop, a < v b (ρ-σ) :=
    hw.frequently ((WeakDual.eval_continuous (ρ-σ)).continuousAt.eventually (lt_mem_nhds ha'))
  obtain ⟨b,hb',hu',hsb⟩ := (hw'.and_eventually
    ((hu.eventually (gt_mem_nhds ha)).and
      (hs'.eventually (gt_mem_nhds (lt_top_iff_ne_top.mpr hσ))))).exists
  have hc := (abs_le.mp (bounded_pairing hb b ((ρ-σ)-(r b-s b)))).2
  rw [map_sub] at hc
  change (A b (s b)).toReal + ε b - (A b (r b)).toReal + C*‖ρ-σ-(r b-s b)‖ < a at hu'
  linarith [(hv b).2 (s b) hsb.ne]

theorem exists_support : ∃ w, MapClusterPt w atTop v ∧ Fit F ρ w 0 := by
  have hc := WeakDual.isCompact_closedBall (0 : StrongDual ℝ X) C
  have hh : ∀ᶠ b in atTop, (v b).toStrongDual ∈ Metric.closedBall (0 : StrongDual ℝ X) C :=
    Eventually.of_forall fun b => by simpa [Metric.mem_closedBall] using hb b
  obtain ⟨w,_,hw⟩ := hc.exists_mapClusterPt (u := v) (f := atTop)
    (le_principal_iff.mpr (mem_map.mpr hh))
  exact ⟨w,hw,cluster_support h hr hf hb he hv hw⟩

end

end DFT.Continuum.Torus.Grid.Inverse
