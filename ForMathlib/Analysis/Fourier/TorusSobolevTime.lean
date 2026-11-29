/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import ForMathlib.Analysis.Fourier.TorusSobolevWeakGen

/-!
# Time limits in the weak-derivative Sobolev norm on the torus

## Main results

`tendsto_sobolev_iff_wsNormSq` compares limits on the Sobolev domain, including
one-sided and punctured limits. The one-body corollaries apply to the time regularity
of potentials and prescribed densities. Statements pending approval.
-/

open Filter Topology Set UnitAddTorus

namespace ForMathlib

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Squared Sobolev norm obtained by summing the squared norms of all distributional
derivatives of order at most `s`. Only used on `MemWs s`. -/
noncomputable def wsNormSq (s : ℕ) (f : TorusL2 d) : ℝ := by
  classical
  exact ∑ α ∈ multiIdxLeOn d s,
    ‖(if h : ∃ g, HasWeakDerivMulti α f g then h.choose else 0 : TorusL2 d)‖ ^ 2

/-- Vanishing of the Fourier and weak-derivative Sobolev norms is equivalent
along any filter on which the functions eventually belong to the Sobolev space. -/
theorem tendsto_sobolev_iff_wsNormSq {ι : Type*} {l : Filter ι} (s : ℕ) (f : ι → TorusL2 d)
    (hf : ∀ᶠ i in l, MemWs s (f i)) :
    Tendsto (fun i => ∑' n, (1 + torusKSq n ^ s) * ‖mFourierCoeff (f i) n‖ ^ 2) l (𝓝 0) ↔
      Tendsto (fun i => wsNormSq s (f i)) l (𝓝 0) := by
  classical
  let A (i : ι) := ∑' n, (1 + torusKSq n ^ s) * ‖mFourierCoeff (f i) n‖ ^ 2
  obtain ⟨c, C, hc, _, h⟩ := sobolev_norm_equiv d s
  have bounds : ∀ᶠ i in l, c * A i ≤ wsNormSq s (f i) ∧ wsNormSq s (f i) ≤ C * A i := by
    filter_upwards [hf] with i hi
    let g (α : d → ℕ) := if h : ∃ g, HasWeakDerivMulti α (f i) g then h.choose else 0
    exact (h (f i) g (fun α hα => by
      have he := hi α (mem_multiIdxLeOn.mp hα)
      change HasWeakDerivMulti α (f i) (if h : ∃ g, HasWeakDerivMulti α (f i) g then h.choose else 0)
      rw [dite_eq_left he]
      exact he.choose_spec)).2
  change Tendsto A l (𝓝 0) ↔ _
  constructor
  · intro ha
    apply squeeze_zero' _ (bounds.mono fun _ h => h.2) (by simpa using ha.const_mul C)
    exact Eventually.of_forall fun i => Finset.sum_nonneg fun _ _ => sq_nonneg _
  · intro hb
    apply squeeze_zero' _ _ (by simpa using hb.const_mul c⁻¹)
    · exact Eventually.of_forall fun i => tsum_nonneg fun n =>
        mul_nonneg (by have := torusKSq_nonneg n; positivity) (sq_nonneg _)
    · filter_upwards [bounds] with i hi
      rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
      exact hi.1

end ForMathlib

namespace DFT.Continuum.Torus.TDDFT

open ForMathlib

variable {D : ℕ}

private theorem coeff_sub_pos (f g : TorusL2 (Fin D)) :
    mFourierCoeff (⇑(f - g)) = mFourierCoeff f - mFourierCoeff g := by
  funext n
  simp only [← torusBasis_repr, map_sub, lp.coeFn_sub, Pi.sub_apply]

private theorem coeff_smul_pos (r : ℝ) (f : TorusL2 (Fin D)) :
    mFourierCoeff (⇑(r • f)) = r • mFourierCoeff f := by
  funext n
  have h : r • f = (r : ℂ) • f := RCLike.real_smul_eq_coe_smul r f
  simp only [h, ← torusBasis_repr, map_smul, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, Complex.real_smul]

private theorem memHs_coeff_iff_ws (s : ℕ) (f : TorusL2 (Fin D)) :
    MemHs s (mFourierCoeff f) ↔ MemWs s f :=
  summable_sobolev_iff_hasWeakDerivMulti s f

/-- Closed-interval Sobolev continuity in terms of weak spatial derivatives. -/
theorem contHs_iff_wsNormSq (s : ℕ) (f : ℝ → TorusL2 (Fin D)) (T : ℝ) :
    ContHs s (fun t => mFourierCoeff (f t)) T ↔
      (∀ t ∈ Icc 0 T, MemWs s (f t)) ∧ ∀ t ∈ Icc 0 T,
        Tendsto (fun r => wsNormSq s (f r - f t)) (𝓝[Icc 0 T] t) (𝓝 0) := by
  unfold ContHs
  simp_rw [← memHs_coeff_iff_ws]
  refine and_congr_right fun hm => forall₂_congr fun t ht => ?_
  simp_rw [← coeff_sub_pos]
  apply tendsto_sobolev_iff_wsNormSq
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (memHs_coeff_iff_ws _ _).mp (coeff_sub_pos _ _ ▸ (hm r hr).sub (hm t ht))

/-- Closed-interval differentiation in the Sobolev norm. The curve must take values
in the Sobolev domain, as it does in the density trajectory class. -/
theorem hasDerivHs_iff_wsNormSq (s : ℕ) (f g : ℝ → TorusL2 (Fin D)) (T : ℝ)
    (hf : ∀ t ∈ Icc 0 T, MemWs s (f t)) :
    HasDerivHs s (fun t => mFourierCoeff (f t)) (fun t => mFourierCoeff (g t)) T ↔
      (∀ t ∈ Icc 0 T, MemWs s (g t)) ∧ ∀ t ∈ Icc 0 T,
        Tendsto (fun r => wsNormSq s ((r - t)⁻¹ • (f r - f t) - g t))
          (𝓝[Icc 0 T \ {t}] t) (𝓝 0) := by
  unfold HasDerivHs
  simp_rw [← memHs_coeff_iff_ws]
  refine and_congr_right fun hm => forall₂_congr fun t ht => ?_
  simp_rw [← coeff_sub_pos, ← coeff_smul_pos, ← coeff_sub_pos]
  apply tendsto_sobolev_iff_wsNormSq
  filter_upwards [self_mem_nhdsWithin] with r hr
  apply (memHs_coeff_iff_ws _ _).mp
  rw [coeff_sub_pos, coeff_smul_pos, coeff_sub_pos]
  exact (((memHs_coeff_iff_ws _ _).mpr (hf r hr.1)).sub
    ((memHs_coeff_iff_ws _ _).mpr (hf t ht)) |>.smul _).sub (hm t ht)

end DFT.Continuum.Torus.TDDFT
