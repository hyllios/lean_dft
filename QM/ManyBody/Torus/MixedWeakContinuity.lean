/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import QM.ManyBody.Torus.Basic
import ForMathlib.Analysis.Normed.WeightedWeakContinuity

/-!
# Weak time continuity in the mixed many-body space

## Main results

* `weak_continuous_h12` tests the mixed Hilbert curve against every vector using
  only L² continuity and a uniform bound in the mixed space.
-/

open DFT DFT.Continuum DFT.Continuum.Torus DFT.Continuum.Torus.TDDFT

namespace QM.ManyBody.Torus

open Set Filter Topology
open scoped lp

/-- The weak continuity used at TeX line 1287, prior to continuity of the energy.
Tests range over all vectors in square-root-weighted Fourier coordinates. -/
theorem weak_continuous_h12 {N D : ℕ} {T B : ℝ} {f : ℝ → Wf N D}
    (hc : ContL2N f T) (hb : ∀ t ∈ Icc 0 T, MemH12 (f t) ∧ normH12Sq (f t) ≤ B) :
    let w := fun p : Fin N → Mom D => (1 + kSq (totalMom p)^2) * (1 + kSqN p)
    ∀ z : ℓ²(Fin N → Mom D, ℂ),
      ContinuousOn (fun t => inner ℂ (ForMathlib.weightedCoordinates w (f t)) z) (Icc 0 T) := by
  let w := fun p : Fin N → Mom D => (1 + kSq (totalMom p)^2) * (1 + kSqN p)
  have hw (p) : 0 ≤ w p := by dsimp [w]; positivity [kSqN_nonneg p]
  dsimp only
  intro z t ht
  have hin : ∀ᶠ s in 𝓝[Icc 0 T] t, s ∈ Icc 0 T := self_mem_nhdsWithin
  apply ForMathlib.weighted_tendsto_weak (w := w) hw (B := B)
    (hin.mono fun s hs => hb s hs) (hb t ht).1
  intro p
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa using (hc.2 t ht).sqrt)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hm : MemL2N (f s - f t) := by
    have h := summable_weighted_sub (w := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
      (by simpa [MemL2N] using hc.1 s hs) (by simpa [MemL2N] using hc.1 t ht)
    simpa [MemL2N] using h
  exact Real.le_sqrt_of_sq_le (hm.le_tsum p (fun _ _ => sq_nonneg _))

end QM.ManyBody.Torus
