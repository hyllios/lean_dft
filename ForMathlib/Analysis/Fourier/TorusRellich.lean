/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import ForMathlib.Analysis.Fourier.TorusSobolevBounds
import ForMathlib.Analysis.Fourier.TorusSobolevWeakGen

/-!
# Compact Sobolev balls in the configuration-space L² of a torus

## Main results

* `isCompact_torusH1Ball` gives compactness in L² in any finite dimension.
* `mem_torusH1Ball_iff` computes the ball constraint from the actual weak derivatives.
-/

noncomputable section

namespace ForMathlib

open UnitAddTorus Filter Topology Set

variable {N : ℕ}

/-- The periodic H¹ ball with squared radius `B`, considered as a subset of L². -/
def torusH1Ball (N : ℕ) (B : ℝ) : Set (TorusL2 (Fin N)) :=
  {u | Summable (fun k => (1 + kSq k) * ‖mFourierCoeff u k‖ ^ 2) ∧
    ∑' k, (1 + kSq k) * ‖mFourierCoeff u k‖ ^ 2 ≤ B}

theorem mem_torusH1Ball_iff (u : TorusL2 (Fin N)) (hu : MemWs 1 u) (B : ℝ) :
    u ∈ torusH1Ball N B ↔
      ‖u‖ ^ 2 + ∑ j : Fin N, ‖(hu (Pi.single j 1) (by simp)).choose‖ ^ 2 ≤ B := by
  let g (j : Fin N) := (hu (Pi.single j 1) (by simp)).choose
  have coeff (k : Mom N) (j : Fin N) :
      ‖mFourierCoeff (g j) k‖ ^ 2 =
        kPowOn (Pi.single j 1) k * ‖mFourierCoeff u k‖ ^ 2 := by
    rw [(hasWeakDerivMulti_iff _ _ _).mp (hu (Pi.single j 1) (by simp)).choose_spec,
      norm_mul, mul_pow, ← norm_sq_symbolPowOn]
    rfl
  have hfun : (fun k => (1 + kSq k) * ‖mFourierCoeff u k‖ ^ 2) =
      fun k => ‖mFourierCoeff u k‖ ^ 2 + ∑ j, ‖mFourierCoeff (g j) k‖ ^ 2 := by
    funext k
    simp only [coeff, ← Finset.sum_mul, kPowOn_single, pow_one, ← Finset.mul_sum,
      kSq, add_mul, one_mul]
  have hs := summable_sum (s := Finset.univ) (fun j _ => summable_sq_mFourierCoeff (g j))
  change (_ ∧ _ ≤ B) ↔ _
  rw [hfun]
  simp only [((summable_sq_mFourierCoeff u).add hs), true_and,
    (summable_sq_mFourierCoeff u).tsum_add hs,
    Summable.tsum_finsetSum (fun j _ => summable_sq_mFourierCoeff (g j)),
    ← norm_sq_eq_tsum_mFourierCoeff]
  rfl

theorem memWs_of_mem_torusH1Ball {B : ℝ} {u : TorusL2 (Fin N)} (hu : u ∈ torusH1Ball N B) :
    MemWs 1 u := by
  apply (summable_sobolev_iff_hasWeakDerivMulti 1 u).mp
  simpa only [pow_one, torusKSq, kSq] using hu.1

theorem isCompact_torusH1Ball (N : ℕ) (B : ℝ) : IsCompact (torusH1Ball N B) := by
  apply isCompact_iff_isSeqCompact.mpr
  intro u hu
  obtain ⟨φ, c, hφ, _, hc, hlim⟩ := exists_subseq_tendsto_weighted
    (ι := Mom N) (w := fun _ => 1) (w' := fun k => 1 + kSq k)
    (fun _ => zero_le_one) (fun k => by have := kSq_nonneg k; positivity)
    (fun R => (finite_kSq_le (R - 1)).subset (by
      intro k hk; change 1 + kSq k ≤ R * 1 at hk; change kSq k ≤ R - 1; linarith))
    (c := fun i k => mFourierCoeff (u i) k) (B := B) hu
  have hs : Summable fun k => ‖c k‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => by
      have := mul_nonneg (kSq_nonneg k) (sq_nonneg ‖c k‖); linarith) hc.1
  let z := ofCoeff c hs
  refine ⟨z, ?_, φ, hφ, ?_⟩
  · simpa only [torusH1Ball, mem_ofPred_eq, z, mFourierCoeff_ofCoeff] using hc
  have hd (i : ℕ) : ‖u (φ i) - z‖ ^ 2 =
      ∑' k, ‖mFourierCoeff (u (φ i)) k - c k‖ ^ 2 := by
    rw [norm_sq_eq_tsum_mFourierCoeff]
    apply tsum_congr
    intro k
    simp only [← torusBasis_repr, map_sub, lp.coeFn_sub, Pi.sub_apply]
    rw [torusBasis_repr z, mFourierCoeff_ofCoeff]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp hlim
  simpa only [Function.comp_def, Pi.sub_apply, one_mul, ← hd,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h

end ForMathlib
