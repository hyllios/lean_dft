/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.FixedInteraction

/-!
# Repulsion on the antisymmetric two-particle space

## Main results

* `positiveOnPairs_of_transpose` transports pair-sector positivity under transposition.
-/

namespace QM.Green
open Matrix Complex QM.ManyBody
open scoped ComplexOrder
variable {M : ℕ} {V W : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ}

/-- Repulsiveness on the physical antisymmetric pair sector, expressed as a quadratic form. -/
def PositiveOnPairs (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) : Prop :=
  ∀ Φ : Fock M, IsNState 2 Φ → 0 ≤ (expectL Φ (twoBody V)).re

private lemma expect_dot (ψ : Fock M) (A : FockOp M) :
    expectL ψ A = star ψ.ofLp ⬝ᵥ A *ᵥ ψ.ofLp := by
  change inner ℂ (WithLp.toLp 2 ψ.ofLp) (toFockCLM A (WithLp.toLp 2 ψ.ofLp)) = _
  rw [toEuclideanCLM_toLp, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]

lemma positiveOnPairs_of_psd (h : (twoBody V).PosSemidef) : PositiveOnPairs V := by
  intro ψ _
  rw [expect_dot]
  exact h.re_dotProduct_nonneg _

lemma positiveOnPairs_of_transpose (he : twoBody W = (twoBody V)ᵀ)
    (h : PositiveOnPairs V) : PositiveOnPairs W := by
  intro ψ hn
  let φ : Fock M := WithLp.toLp 2 (star ψ.ofLp)
  have hφ : IsNState 2 φ := by
    apply isNState_of_support
    · rw [← hn.1, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      simp [φ, Pi.star_apply]
    · intro s hs
      change star (ψ s) = 0
      rw [isNState_apply_eq_zero hn hs, star_zero]
  have hv := h φ hφ
  rw [expect_dot] at hv ⊢
  rw [he, dotProduct_transpose_mulVec]
  simpa only [φ, WithLp.ofLp_toLp, star_star] using hv

end QM.Green
