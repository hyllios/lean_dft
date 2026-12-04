/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Momentum.Regularity.Ops
import ForMathlib.Analysis.SpecialFunctions.Inequalities
import ForMathlib.Analysis.Fourier.TorusMomenta
import ForMathlib.Analysis.Fourier.TorusTruncatedSymbol

/-!
# The symbol estimates of Lemma 3.8 (regularized energy propagation)

Pointwise estimates behind Lemma 3.8 of arXiv:2611.22942, with the truncated total momentum
`|P|_M = min(|P|, M)`; we write `b_M(P) = |P|²_M = min(|P|², M²)` (`rgB`; it and `rg_b_comm`
are in `ForMathlib/Analysis/Fourier/TorusTruncatedSymbol.lean`).

* `rg_xi_bound`: the bound (3.14) on
  `Ξ = (|p⃗|² + K)(|P|⁴_M - |q|⁴_M) - (|p⃗'|² + K)(|P - q|⁴_M - |q|⁴_M)`, `p⃗' = p⃗ - q e₁`:
  `|Ξ| ≤ C ⟨p⃗⟩⟨|P|_M⟩² ⟨p⃗'⟩⟨|P - q|_M⟩² (1 + ⟨q⟩²/⟨P⟩² + ⟨q⟩²/⟨P - q⟩²)`,
  with `C` depending on `N` and `K` only (not on `M`).

The proof of (3.14) follows the paper: by the symmetry `(p⃗, q) ↦ (p⃗', -q)` (which changes the
sign of `Ξ`) one may assume `|P - q| ≤ |P|`; then `Ξ = (|p⃗|² - |p⃗'|²)(|P|⁴_M - |q|⁴_M)
+ (|p⃗'|² + K)(|P|⁴_M - |P - q|⁴_M)` and one distinguishes `|q| ≤ |P - q|` and `|q| > |P - q|`.
It is first proved for real numbers (`rg_xi_core`, `rg_xi_real`, in
`ForMathlib/Analysis/SpecialFunctions/Inequalities.lean`).

All statements here are *pending approval* (`docs/AGENTS.md` §4).
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open Set

variable {D N : ℕ}

/-! ## The momentum-space bounds -/

section NeZero

variable [NeZero N]

/-- The total momentum of `p⃗ - q e₁` is `P - q`. -/
theorem rg_totalMom_update (p : Fin N → Mom D) (q : Mom D) :
    totalMom (Function.update p 0 (p 0 - q)) = totalMom p - q := by
  simp only [totalMom]
  rw [von_sum_update]
  abel

/-- **(3.14)** in momentum space: for `p⃗' = p⃗ - q e₁`, `P = ∑ⱼ pⱼ`,
`|Ξ| ≤ C ⟨p⃗⟩(1 + b_M(P)) ⟨p⃗'⟩(1 + b_M(P - q)) (1 + ⟨q⟩²/⟨P⟩² + ⟨q⟩²/⟨P - q⟩²)`, with
`C = 60 (√N + 1)² (1 + K)` independent of `M`. -/
theorem rg_xi_bound {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) (p : Fin N → Mom D) (q : Mom D) :
    |(kSqN p + K) * (rgB M (totalMom p) ^ 2 - rgB M q ^ 2)
        - (kSqN (Function.update p 0 (p 0 - q)) + K)
          * (rgB M (totalMom p - q) ^ 2 - rgB M q ^ 2)|
      ≤ (60 * (√N + 1) ^ 2 * (1 + K))
        * (√(1 + kSqN p) * √(1 + kSqN (Function.update p 0 (p 0 - q)))
          * (1 + rgB M (totalMom p)) * (1 + rgB M (totalMom p - q)))
        * (1 + (1 + kSq q) / (1 + kSq (totalMom p))
          + (1 + kSq q) / (1 + kSq (totalMom p - q))) := by
  set p' := Function.update p 0 (p 0 - q) with hp'
  set P := totalMom p with hP
  set u := √(kSqN p)
  set u' := √(kSqN p')
  set X := √(kSq P)
  set Y := √(kSq (P - q))
  set Q := √(kSq q)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hu' : 0 ≤ u' := Real.sqrt_nonneg _
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  have hY : 0 ≤ Y := Real.sqrt_nonneg _
  have hQ : 0 ≤ Q := Real.sqrt_nonneg _
  have su : u ^ 2 = kSqN p := Real.sq_sqrt (kSqN_nonneg p)
  have su' : u' ^ 2 = kSqN p' := Real.sq_sqrt (kSqN_nonneg p')
  have sX : X ^ 2 = kSq P := Real.sq_sqrt (kSq_nonneg _)
  have sY : Y ^ 2 = kSq (P - q) := Real.sq_sqrt (kSq_nonneg _)
  have sQ : Q ^ 2 = kSq q := Real.sq_sqrt (kSq_nonneg _)
  have hn : 1 ≤ √(N : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  -- triangle inequalities
  have hXY : |X - Y| ≤ Q := by
    have := rg_abs_sqrt_kSq_sub P (P - q); rwa [sub_sub_cancel] at this
  have hQXY : Q ≤ X + Y := by
    have := sqrt_kSq_add_le P (-(P - q))
    rwa [kSq_neg, show P + -(P - q) = q by abel] at this
  have hXu : X ≤ √N * u := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg N)]; exact Real.sqrt_le_sqrt (kSq_totalMom_le p)
  have hYu : Y ≤ √N * u' := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg N)]
    have := kSq_totalMom_le p'
    rw [hp', rg_totalMom_update] at this
    exact Real.sqrt_le_sqrt this
  -- the first momentum
  set α := √(kSq (p 0))
  set β := √(kSq (p 0 - q))
  have hα : 0 ≤ α := Real.sqrt_nonneg _
  have hβ : 0 ≤ β := Real.sqrt_nonneg _
  have sα : α ^ 2 = kSq (p 0) := Real.sq_sqrt (kSq_nonneg _)
  have sβ : β ^ 2 = kSq (p 0 - q) := Real.sq_sqrt (kSq_nonneg _)
  have hαβ : |α - β| ≤ Q := by
    have := rg_abs_sqrt_kSq_sub (p 0) (p 0 - q); rwa [sub_sub_cancel] at this
  have hαu : α ≤ u := Real.sqrt_le_sqrt (kSq_le_kSqN p 0)
  have hβu : β ≤ u' := by
    have := kSq_le_kSqN p' 0
    rw [hp', Function.update_self] at this
    exact Real.sqrt_le_sqrt this
  have hupd : kSqN p' = kSqN p - α ^ 2 + β ^ 2 := by
    rw [sα, sβ, hp', ne_kSqN_update]
  have hd : |u ^ 2 - u' ^ 2| ≤ Q * (u + u') := by
    rw [su, su', hupd, show kSqN p - (kSqN p - α ^ 2 + β ^ 2) = (α - β) * (α + β) by ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ α + β)]
    exact mul_le_mul hαβ (by linarith) (by positivity) hQ
  have hαβ' := abs_le.mp hαβ
  have hu'Q : u' ≤ u + Q := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [su', hupd, ← su]
    nlinarith only [hαβ'.1, hαβ'.2, hα, hβ, hQ, hαu, hu]
  have huQ : u ≤ u' + Q := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    have hk : kSqN p = kSqN p' + α ^ 2 - β ^ 2 := by linarith
    rw [su, hk, ← su']
    nlinarith only [hαβ'.1, hαβ'.2, hα, hβ, hQ, hβu, hu']
  have h := rg_xi_real (K := K) (M := M) hu hu' hX hY hQ hM hn hK
    (v := √(1 + kSqN p)) (v' := √(1 + kSqN p'))
    (by rw [Real.sq_sqrt (add_nonneg zero_le_one (kSqN_nonneg _)), su]) (Real.sqrt_nonneg _)
    (by rw [Real.sq_sqrt (add_nonneg zero_le_one (kSqN_nonneg _)), su']) (Real.sqrt_nonneg _)
    hXY hQXY hXu hYu hd hu'Q huQ
  have eX : min X M ^ 4 = rgB M P ^ 2 := by
    change min (√(kSq P)) M ^ 4 = _; rw [rgB_eq_sq hM]; ring
  have eY : min Y M ^ 4 = rgB M (P - q) ^ 2 := by
    change min (√(kSq (P - q))) M ^ 4 = _; rw [rgB_eq_sq hM]; ring
  have eQ : min Q M ^ 4 = rgB M q ^ 2 := by
    change min (√(kSq q)) M ^ 4 = _; rw [rgB_eq_sq hM]; ring
  have eX2 : min X M ^ 2 = rgB M P := (rgB_eq_sq hM P).symm
  have eY2 : min Y M ^ 2 = rgB M (P - q) := (rgB_eq_sq hM (P - q)).symm
  rwa [eX, eY, eQ, eX2, eY2, su, su', sX, sY, sQ] at h

end NeZero

end DFT.Continuum.Torus.TimeDependent.Density
