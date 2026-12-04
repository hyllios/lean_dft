/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Damped.Energy
import QM.ManyBody.Torus.SpinComponents

/-!
# Positive damping form of a finite spin density

## Main results

* `spin_damping_form` gives absolute summability and positivity on the H¹ test domain.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Complex
open scoped ComplexConjugate

variable {D N : ℕ} [NeZero N] {σ : Type*} [Fintype σ]

/-- The damping power is a sum of positive orbital quadratic forms. All Fourier
sums converge absolutely for an H¹ test and a componentwise H¹₂ spinor. -/
theorem spin_damping_form (hD : D ≤ 3) (x : (Fin N → σ) → Wf N D)
    (hx : ∀ ξ, MemH12 (x ξ)) {g : Fn D} (hg : MemHs 1 g) :
    let d := fun m => (conj (g m) * kAct (spinSummedDensity x) g m).re
    Summable d ∧ 0 ≤ ∑' m, d m := by
  classical
  obtain ⟨_, _, hc⟩ := du_l1_le_H2 (D := D) hD
  have hr ξ := density_memHs_two hD (hx ξ)
  have hK ξ := (du_pair_kAct_bound (hc _ (hr ξ)).1 hg).1
  have hp ξ : Summable fun m => conj (g m) * kAct (density (x ξ)) g m :=
    Summable.of_norm_bounded (hK ξ) fun m => by simp
  have hsum m : kAct (spinSummedDensity x) g m = ∑ ξ, kAct (density (x ξ)) g m := by
    simp only [spinSummedDensity, kAct, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
    exact Summable.tsum_finsetSum fun ξ _ => summable_kAct
      (memHs_mono (by decide) (hr ξ)) (memHs_mono (by decide) hg) m
  dsimp only
  simp_rw [hsum, Finset.mul_sum, Complex.re_sum]
  have hS ξ : Summable fun m => (conj (g m) * kAct (density (x ξ)) g m).re :=
    (hp ξ).mapL Complex.reCLM
  refine ⟨summable_sum (fun ξ _ => hS ξ), ?_⟩
  rw [Summable.tsum_finsetSum fun ξ _ => hS ξ]
  apply Finset.sum_nonneg
  intro ξ _
  rw [← Complex.re_tsum (hp ξ)]
  exact du_re_kAct_density_nonneg hD (hx ξ) hg

end DFT.Continuum.Torus.TimeDependent.Density
