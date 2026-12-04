/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import QM.ManyBody.Torus.Bilinear

/-!
# Elementary facts about the `N`-body objects on the torus

Facts about the objects of `QM/ManyBody/Torus/Defs.lean`, used in
`DFT/Continuum/Torus/TimeDependent/Density/Momentum/Basic/NonlinearPotential.lean`. The declarations retain the namespace
`DFT.Continuum.Torus.TDDFT` until upstreamed.

All statements here are *pending approval* (`docs/AGENTS.md` §4).

## Main results

* `du_normH12Sq_nonneg`, `ContH12.bdd`: `‖Ψ‖²_{H¹₂} ≥ 0`; continuous curves in `H¹₂` on `[0,T]` are
  bounded.
* `IsSolution.congr`: a solution for `W` is a solution for every `W'` equal to `W` on `[0,T]`.
* `rhoBil_neg`, `isReal_density`, `isReal_divCurrent`: `ρ_{Ψ₁,Ψ₂}(-k) = conj ρ_{Ψ₂,Ψ₁}(k)`, so the
  density and the divergence of the current are real.
-/

open DFT DFT.Continuum DFT.Continuum.Torus DFT.Continuum.Torus.TDDFT

namespace QM.ManyBody.Torus

open Complex Filter Set Topology
open scoped ComplexConjugate

variable {D N : ℕ}

/-- `‖Ψ‖²_{H¹₂} ≥ 0`. -/
theorem du_normH12Sq_nonneg (Ψ : Wf N D) : 0 ≤ normH12Sq Ψ :=
  tsum_nonneg fun pv => mul_nonneg (mul_nonneg (by have := kSq_nonneg (totalMom pv); positivity)
    (by have := kSqN_nonneg pv; linarith)) (sq_nonneg _)

/-- A continuous curve in `H¹₂` on `[0,T]` is bounded. -/
theorem ContH12.bdd {Ψ : ℝ → Wf N D} {T : ℝ} (hΨ : ContH12 Ψ T) :
    ∃ B : ℝ, ∀ t ∈ Icc 0 T, MemH12 (Ψ t) ∧ normH12Sq (Ψ t) ≤ B := by
  obtain ⟨B, hB⟩ := bdd_of_tendsto_weighted
    (w := fun pv => (1 + kSq (totalMom pv) ^ 2) * (1 + kSqN pv))
    (fun pv => mul_nonneg (by linarith [one_le_weight 2 (totalMom pv)])
      (by linarith [kSqN_nonneg pv])) hΨ.1 hΨ.2
  exact ⟨B, fun t ht => ⟨hΨ.1 t ht, hB t ht⟩⟩

/-- Solutions only depend on the potential on `[0,T]`. -/
theorem IsSolution.congr {Vee : Fn D} {W W' : ℝ → Fn D} {Ψ₀ : Wf N D} {T : ℝ} {Ψ : ℝ → Wf N D}
    (h : IsSolution Vee W Ψ₀ T Ψ) (hW : ∀ t ∈ Icc 0 T, W t = W' t) :
    IsSolution Vee W' Ψ₀ T Ψ := by
  obtain ⟨h1, h2, Ψ', h3, h4, h5⟩ := h
  refine ⟨h1, h2, Ψ', h3, h4, fun t ht => ?_⟩
  rw [← hW t ht]
  exact h5 t ht

section NeZero

variable [NeZero N]

/-- `ρ_{Ψ₁,Ψ₂}(-k) = conj ρ_{Ψ₂,Ψ₁}(k)`. -/
theorem rhoBil_neg (Ψ₁ Ψ₂ : Wf N D) (m : Mom D) :
    rhoBil Ψ₁ Ψ₂ (-m) = conj (rhoBil Ψ₂ Ψ₁ m) := by
  simp only [rhoBil, map_mul, Complex.conj_tsum, map_natCast, Complex.conj_conj]
  congr 1
  rw [← (shiftFirst (N := N) m).tsum_eq
    (fun pv => conj (Ψ₁ pv) * Ψ₂ (Function.update pv 0 (pv 0 + -m)))]
  congr 1
  funext pv
  simp [shiftFirst]
  ring

theorem isReal_density (Ψ : Wf N D) : IsReal (density Ψ) := fun m => rhoBil_neg Ψ Ψ m

theorem isReal_divCurrent (Ψ : Wf N D) : IsReal (divCurrent Ψ) := by
  intro m
  simp only [divCurrent, rhoBil_neg, map_mul, map_sub, map_neg, Complex.conj_I]
  ring

end NeZero

end QM.ManyBody.Torus
