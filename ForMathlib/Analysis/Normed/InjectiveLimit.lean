/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Stability under perturbations of an injective linear system

## Main results

* `ContinuousLinearMap.tendsto_of_injective_limit` gives convergence of solutions
  from convergence of the operators and right hand sides.
-/

open Filter Topology
open scoped NNReal

namespace ContinuousLinearMap

variable {𝕜 E F α : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

theorem tendsto_of_injective_limit {f : E →L[𝕜] F} {g : α → E →L[𝕜] F}
    {x : E} {y : α → E} {l : Filter α} (hf : Function.Injective f)
    (hg : Tendsto g l (𝓝 f)) (hy : Tendsto (fun i => g i (y i)) l (𝓝 (f x))) :
    Tendsto y l (𝓝 x) := by
  obtain ⟨K, hK, h⟩ := f.injective_iff_antilipschitz.mp hf
  let c := K⁻¹ / 2
  have hc : c < K⁻¹ := half_lt_self (inv_pos_of_pos hK)
  have he : ∀ᶠ i in l, ‖g i - f‖₊ < c :=
    hg.eventually (eventually_nnNorm_sub_lt f (half_pos (inv_pos_of_pos hK)))
  have ht : Tendsto (fun i => g i (y i - x)) l (𝓝 0) := by
    have hx : Tendsto (fun i => g i x) l (𝓝 (f x)) :=
      ((continuous_clm_apply.mp continuous_id x).tendsto f).comp hg
    simpa only [map_sub, sub_self] using hy.sub hx
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let C : ℝ := ((K⁻¹ - c)⁻¹ : ℝ≥0)
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g := fun i => C * ‖g i (y i - x)‖) _ (by simpa using ht.norm.const_mul C)
  filter_upwards [he] with i hi
  have hl : LipschitzWith c (⇑(g i) - ⇑f) := (g i - f).lipschitzWith.weaken hi.le
  exact ZeroHomClass.bound_of_antilipschitz (g i) (h.add_sub_lipschitzWith hl hc) _

end ContinuousLinearMap
