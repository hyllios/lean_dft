/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.Normed.Module.Basic

/-!
# A norm bound for finite summation by parts

## Main results

* `Finset.norm_sum_smul_le_of_sum_eq_zero` bounds a weighted sum by the scalar increments
  and the norms of the cumulative vector sums.
-/

namespace Finset

/-- If the vectors sum to zero, the endpoint term in Abel summation vanishes. -/
theorem norm_sum_smul_le_of_sum_eq_zero {𝕜 E : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (f : ℕ → 𝕜) (v : ℕ → E) (n : ℕ)
    (hv : ∑ j ∈ range (n + 1), v j = 0) :
    ‖∑ j ∈ range (n + 1), f j • v j‖ ≤
      ∑ j ∈ range n, ‖f (j + 1) - f j‖ * ‖∑ k ∈ range (j + 1), v k‖ := by
  rw [sum_range_by_parts, hv, smul_zero, zero_sub, norm_neg, Nat.add_sub_cancel]
  exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun _ _ => norm_smul _ _)

end Finset
