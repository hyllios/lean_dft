/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import ForMathlib.Analysis.Fourier.TorusSobolevTime
import QM.ManyBody.Torus.Position.Solution

/-!
# Continuity in the many-body weak-derivative norm

## Main results

`contHsN_iff_wsNormSq` expresses the time continuity of a state using the
spatial distributional derivatives on the full configuration torus.
Statement pending approval.
-/

open DFT DFT.Continuum DFT.Continuum.Torus DFT.Continuum.Torus.TDDFT

namespace QM.ManyBody.Torus

open ForMathlib Filter Topology Set UnitAddTorus

open scoped lp

variable {N D : ℕ}

/-- A continuously differentiable ℓ² curve has a continuous derivative in the coefficient norm. -/
theorem hasDerivL2N_of_hasDerivWithinAt {T : ℝ} (ψ g : ℝ → ℓ²(Fin N → Mom D, ℂ))
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (g t) (Icc 0 T) t)
    (hc : ContinuousOn g (Icc 0 T)) :
    HasDerivL2N (fun t => ψ t) (fun t => g t) T ∧ ContL2N (fun t => g t) T := by
  have hm (z : ℓ²(Fin N → Mom D, ℂ)) : MemL2N z := by
    simpa [MemL2N] using (memℓp_gen_iff (by norm_num) |>.mp z.prop)
  have hn (z : ℓ²(Fin N → Mom D, ℂ)) : normL2SqN z = ‖z‖ ^ 2 := by
    simpa [normL2SqN] using (lp.norm_rpow_eq_tsum (p := 2) (by norm_num) z).symm
  refine ⟨⟨fun t _ => hm (g t), fun t ht => ?_⟩, ⟨fun t _ => hm (g t), fun t ht => ?_⟩⟩
  · have h := (tendsto_iff_norm_sub_tendsto_zero.mp
      (hasDerivWithinAt_iff_tendsto_slope.mp (hd t ht))).pow 2
    simp only [zero_pow (by decide : 2 ≠ 0)] at h
    exact h.congr fun r => (hn (slope ψ t r - g t)).symm
  · have h := (tendsto_iff_norm_sub_tendsto_zero.mp (hc t ht)).pow 2
    simp only [zero_pow (by decide : 2 ≠ 0)] at h
    exact h.congr fun r => (hn (g r - g t)).symm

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

end QM.ManyBody.Torus
