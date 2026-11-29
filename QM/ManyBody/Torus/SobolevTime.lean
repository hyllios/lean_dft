/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import ForMathlib.Analysis.Fourier.TorusSobolevTime
import QM.ManyBody.Torus.RealSolution

/-!
# Continuity in the many-body weak-derivative norm

## Main results

`contHsN_iff_wsNormSq` expresses the time continuity of a state using the
spatial distributional derivatives on the full configuration torus.
Statement pending approval.
-/

namespace DFT.Continuum.Torus.TDDFT

open ForMathlib Filter Topology Set UnitAddTorus

variable {N D : ℕ}

private theorem memHsN_toWf_iff (s : ℕ) (f : TorusL2 (Fin N × Fin D)) :
    MemHsN s (toWf f) ↔ MemWs s f := by
  rw [memHsN_iff_memWs _ _ (memL2N_toWf _), wfToL2_toWf]

private theorem normHsSqN_toWf (s : ℕ) (f : TorusL2 (Fin N × Fin D)) :
    normHsSqN s (toWf f) = ∑' n, (1 + torusKSq n ^ s) * ‖mFourierCoeff f n‖ ^ 2 := by
  have e := sobolev_weight_wfToL2 s (toWf f) (memL2N_toWf f)
  rw [wfToL2_toWf] at e
  rw [e]
  exact ((Equiv.curry (Fin N) (Fin D) ℤ).tsum_eq _).symm

/-- A state curve is continuous in coefficient `H^s` on the closed interval iff it
belongs to `W^{s,2}` there and its time increments tend to zero in the sum of the
squared spatial weak-derivative norms. Together with `hasDerivL2N_iff` and
`contL2N_iff` this gives the position-space strong solution regularity. -/
theorem contHsN_iff_wsNormSq (s : ℕ) (f : ℝ → TorusL2 (Fin N × Fin D)) (T : ℝ) :
    ContHsN s (fun t => toWf (f t)) T ↔
      (∀ t ∈ Icc 0 T, MemWs s (f t)) ∧ ∀ t ∈ Icc 0 T,
        Tendsto (fun r => wsNormSq s (f r - f t)) (𝓝[Icc 0 T] t) (𝓝 0) := by
  unfold ContHsN
  simp_rw [← memHsN_toWf_iff]
  refine and_congr_right fun hm => forall₂_congr fun t ht => ?_
  simp_rw [← toWf_sub, normHsSqN_toWf]
  apply tendsto_sobolev_iff_wsNormSq
  filter_upwards [self_mem_nhdsWithin] with r hr
  apply (memHsN_toWf_iff _ _).mp
  rw [toWf_sub]
  exact ne_memHsN_sub (hm r hr) (hm t ht)

end DFT.Continuum.Torus.TDDFT
