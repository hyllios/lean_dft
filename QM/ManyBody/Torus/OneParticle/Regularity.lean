/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import QM.ManyBody.Torus.Defs

/-!
# One-particle weighted energy domain

## Main results

The total-momentum-weighted space of order two reduces to ordinary H³ for
one particle, as in the discussion following equation (2.9).
Statement pending approval.
-/

open DFT DFT.Continuum DFT.Continuum.Torus DFT.Continuum.Torus.TDDFT

namespace QM.ManyBody.Torus

/-- At N=1 the weighted energy space is H³ (paper, line 549). -/
theorem memH12_one_iff_memHsN_three {D : ℕ} (f : Wf 1 D) :
    MemH12 f ↔ MemHsN 3 f := by
  have ht (p : Fin 1 → Mom D) : totalMom p = p 0 := Fin.sum_univ_one _
  have hk (p : Fin 1 → Mom D) : kSqN p = kSq (p 0) := Fin.sum_univ_one _
  unfold MemHsN MemH12
  simp_rw [ht, hk]
  constructor
  · intro hs
    refine hs.of_nonneg_of_le (fun p => ?_) (fun p => ?_)
    · have := kSq_nonneg (p 0)
      positivity
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      nlinarith [kSq_nonneg (p 0), sq_nonneg (kSq (p 0))]
  · intro hs
    refine (hs.mul_left 4).of_nonneg_of_le (fun p => ?_) (fun p => ?_)
    · have := kSq_nonneg (p 0)
      positivity
    · rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      let x := kSq (p 0)
      have hx := kSq_nonneg (p 0)
      change (1 + x ^ 2) * (1 + x) ≤ 4 * (1 + x ^ 3)
      nlinarith [sq_nonneg (x - 1), mul_nonneg hx (sq_nonneg (x - 1))]

end QM.ManyBody.Torus
