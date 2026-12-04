/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Regularity.H12
import QM.ManyBody.Torus.Position.SobolevTime

/-!
# Continuity in the physical mixed Sobolev norm

## Main results

* `contH12_iff_position` tests both the state and its distributional total-momentum
  square in the weak spatial derivative norm, including at the endpoints.
  Statement pending approval.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open ForMathlib UnitAddTorus Set Filter Topology
variable {N D : ℕ}
local notation "X" => TorusL2 (Fin N × Fin D)

/-- The physical W¹,² graph topology of the distributional total-momentum square. -/
def ContinuousInMixedWs (f : ℝ → X) (T : ℝ) : Prop :=
  ∃ g : ℝ → X, (∀ t ∈ Icc 0 T, HasTotalMomSq (f t) (g t)) ∧
    (∀ t ∈ Icc 0 T, MemWs 1 (f t) ∧ MemWs 1 (g t)) ∧
    ∀ t ∈ Icc 0 T, Tendsto (fun r => wsNormSq 1 (f r - f t)) (𝓝[Icc 0 T] t) (𝓝 0) ∧
      Tendsto (fun r => wsNormSq 1 (g r - g t)) (𝓝[Icc 0 T] t) (𝓝 0)

private theorem graph_iff (f g : X) : HasTotalMomSq f g ↔ toWf g = pSqAct (toWf f) := by
  rw [hasTotalMomSq_iff]
  constructor
  · intro h
    funext p
    simpa only [toWf,pSqAct,rgMul,← kSq_totalMom_curry,Function.curry_uncurry]
      using h (Function.uncurry p)
  · intro h n
    simpa only [toWf,pSqAct,rgMul,kSq_totalMom_curry,Function.uncurry_curry]
      using congrFun h (Function.curry n)

/-- A state curve is strongly continuous in the paper's H¹₂ norm precisely when
both components of its physical momentum-square graph are strongly continuous in
W¹,². Values outside the closed time interval play no role. -/
theorem contH12_iff_position (f : ℝ → X) (T : ℝ) :
    ContH12 (fun t => toWf (f t)) T ↔ ContinuousInMixedWs f T := by
  classical
  let u t := toWf (f t)
  have parts (g : ℝ → X) (hg : ∀ t ∈ Icc 0 T, HasTotalMomSq (f t) (g t))
      (hm : ∀ t ∈ Icc 0 T, MemH12 (u t)) (s t : ℝ) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
      normH12Sq (u s - u t) = normHsSqN 1 (u s - u t) +
        normHsSqN 1 (toWf (g s) - toWf (g t)) := by
    rw [normH12Sq_eq ((hm s hs).sub (hm t ht)), (graph_iff _ _).1 (hg s hs),
      (graph_iff _ _).1 (hg t ht)]
    congr 2
    funext p
    exact mul_sub _ _ _
  constructor
  · intro hf
    have ex t (ht : t ∈ Icc 0 T) : ∃ g, HasTotalMomSq (f t) g ∧ MemWs 1 g := by
      have h := (memH12Pos_iff _ (memL2N_toWf (f t))).2 (hf.1 t ht)
      rw [wfToL2_toWf] at h
      exact h.2
    let g t := if ht : t ∈ Icc 0 T then (ex t ht).choose else 0
    have hg t (ht : t ∈ Icc 0 T) : HasTotalMomSq (f t) (g t) := by
      simpa only [g,dite_eq_left ht] using (ex t ht).choose_spec.1
    have hparts := parts g hg hf.1
    have hpair t (ht : t ∈ Icc 0 T) :
        Tendsto (fun s => normHsSqN 1 (u s - u t)) (𝓝[Icc 0 T] t) (𝓝 0) ∧
        Tendsto (fun s => normHsSqN 1 (toWf (g s) - toWf (g t))) (𝓝[Icc 0 T] t) (𝓝 0) := by
      constructor <;> apply squeeze_zero' (Eventually.of_forall fun s => ne_normHsSqN_nonneg _ _)
        _ (hf.2 t ht) <;> filter_upwards [self_mem_nhdsWithin] with s hs
      · exact (le_add_of_nonneg_right (ne_normHsSqN_nonneg _ _)).trans_eq (hparts s t hs ht).symm
      · exact (le_add_of_nonneg_left (ne_normHsSqN_nonneg _ _)).trans_eq (hparts s t hs ht).symm
    have h₁ := (contHsN_iff_wsNormSq 1 f T).1
      ⟨fun t ht => ((memH12_iff_memHsN_one _).1 (hf.1 t ht)).1,fun t ht => (hpair t ht).1⟩
    have h₂ := (contHsN_iff_wsNormSq 1 g T).1
      ⟨fun t ht => by
        change MemHsN 1 (toWf (g t))
        rw [(graph_iff _ _).1 (hg t ht)]
        exact ((memH12_iff_memHsN_one _).1 (hf.1 t ht)).2,
       fun t ht => (hpair t ht).2⟩
    exact ⟨g,hg,fun t ht => ⟨h₁.1 t ht,h₂.1 t ht⟩,fun t ht => ⟨h₁.2 t ht,h₂.2 t ht⟩⟩
  · rintro ⟨g,hg,hm,hc⟩
    have h₁ := (contHsN_iff_wsNormSq 1 f T).2 ⟨fun t ht => (hm t ht).1,fun t ht => (hc t ht).1⟩
    have h₂ := (contHsN_iff_wsNormSq 1 g T).2 ⟨fun t ht => (hm t ht).2,fun t ht => (hc t ht).2⟩
    have hmem t (ht : t ∈ Icc 0 T) : MemH12 (u t) := (memH12_iff_memHsN_one _).2
      ⟨h₁.1 t ht,(graph_iff _ _).1 (hg t ht) ▸ h₂.1 t ht⟩
    refine ⟨hmem,fun t ht => ?_⟩
    have h := (h₁.2 t ht).add (h₂.2 t ht)
    rw [add_zero] at h
    exact h.congr' (eventually_nhdsWithin_of_forall fun s hs => (parts g hg hmem s t hs ht).symm)

end DFT.Continuum.Torus.TimeDependent.Density
