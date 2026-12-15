/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import ForMathlib.Analysis.Sobolev.Translation

/-!
# Lipschitz composition in the weak derivative domain

## Main results

* `HasL2DirectionalDerivative.comp_lipschitz` transports a directional energy bound
  through a Lipschitz map between Hilbert spaces, including at points of nondifferentiability.
-/

namespace MeasureTheory

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsLocallyFiniteMeasure μ]
  [μ.IsAddRightInvariant] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [TopologicalSpace.SeparableSpace (Lp G 2 μ)]

omit [IsLocallyFiniteMeasure μ] [FiniteDimensional ℝ E] [NormedSpace ℝ E]
    [InnerProductSpace ℝ H] [InnerProductSpace ℝ G] [CompleteSpace G]
    [TopologicalSpace.SeparableSpace (Lp G 2 μ)] in
/-- Pointwise Lipschitz composition controls all translation differences in L². -/
theorem Lp.norm_translate_compLp_sub_le (u : Lp H 2 μ) (a : E)
    {f : H → G} {c : NNReal} (hf : LipschitzWith c f) (h0 : f 0 = 0) :
    ‖Lp.translateL2 (hf.compLp h0 u) a - hf.compLp h0 u‖ ≤
      c * ‖Lp.translateL2 u a - u‖ := by
  have he : Lp.translateL2 (hf.compLp h0 u) a = hf.compLp h0 (Lp.translateL2 u a) := by
    apply Lp.ext
    have hm := measurePreserving_add_right μ a
    refine (Lp.coeFn_compMeasurePreserving _ hm).trans ?_
    refine Filter.EventuallyEq.trans ?_ (hf.coeFn_compLp h0 (Lp.translateL2 u a)).symm
    filter_upwards [hm.quasiMeasurePreserving.ae_eq_comp (hf.coeFn_compLp h0 u),
      Lp.coeFn_compMeasurePreserving u hm] with x hx hy
    exact hx.trans (congrArg f hy.symm)
  rw [he]
  exact hf.norm_compLp_sub_le h0 _ _

/-- The weak directional derivative of a Lipschitz composition obeys the norm bound
even when the pointwise derivative of the outer map does not exist. -/
theorem HasL2DirectionalDerivative.comp_lipschitz
    {w : E} {u v : Lp H 2 μ} (hv : HasL2DirectionalDerivative w u v)
    {f : H → G} {c : NNReal} (hf : LipschitzWith c f) (h0 : f 0 = 0) :
    ∃ z : Lp G 2 μ, HasL2DirectionalDerivative w (hf.compLp h0 u) z ∧ ‖z‖ ≤ c * ‖v‖ := by
  apply exists_hasL2DirectionalDerivative_of_translate_le
  intro t
  refine (Lp.norm_translate_compLp_sub_le u (t • w) hf h0).trans ?_
  rw [mul_left_comm |t|]
  exact mul_le_mul_of_nonneg_left (hv.norm_translate_sub_le t) (by positivity)

end MeasureTheory
