/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import QM.ManyBody.Torus.Defs

/-!
# `N`-body Sobolev classes with real exponents

The `N`-body counterpart of `MemHsR`, `normHsRSq`
(`ForMathlib/Analysis/Fourier/TorusSobolevRealExp.lean`):
`‖Ψ‖²_{H^s(Λ^N)} = ∑_{p⃗} (1 + |p⃗|^{2s}) |Ψ̂(p⃗)|²` with a real exponent `s ≥ 0`, the paper's norm
("the many-body Sobolev spaces, whose norm is defined analogously", arXiv:2611.22942, TeX
l.322–329), `|p⃗|^{2s} = (kSqN p⃗)^s` a real power. For `s ∈ ℕ` these are `MemHsN`, `normHsSqN`.

All definitions and statements here are *pending approval* (repository rule `docs/AGENTS.md` §4).

## Main definitions

* `MemHsRN`, `normHsRSqN`: `N`-body `H^s` with real `s` (paper's weight).

## Main results

* `memHsRN_natCast_iff`, `normHsRSqN_natCast`: agreement with `MemHsN`, `normHsSqN` for `s ∈ ℕ`.
-/

open DFT DFT.Continuum DFT.Continuum.Torus DFT.Continuum.Torus.TDDFT

namespace QM.ManyBody.Torus

variable {D N : ℕ}

/-- `Ψ ∈ H^s(Λ^N)` for real `s`: `∑ (1 + |p⃗|^{2s}) |Ψ̂(p⃗)|² < ∞`. Use only under `0 ≤ s`
(total in `s`, but not a Sobolev class for `s < 0`). -/
def MemHsRN (s : ℝ) (Ψ : Wf N D) : Prop := Summable fun pv => (1 + kSqN pv ^ s) * ‖Ψ pv‖ ^ 2

/-- `‖Ψ‖²_{H^s(Λ^N)} = ∑ (1 + |p⃗|^{2s}) |Ψ̂(p⃗)|²` for real `s`. Use only under `0 ≤ s`
and under `MemHsRN s Ψ`. -/
noncomputable def normHsRSqN (s : ℝ) (Ψ : Wf N D) : ℝ :=
  ∑' pv, (1 + kSqN pv ^ s) * ‖Ψ pv‖ ^ 2

theorem memHsRN_natCast_iff (n : ℕ) (Ψ : Wf N D) : MemHsRN (n : ℝ) Ψ ↔ MemHsN n Ψ := by
  simp only [MemHsRN, MemHsN, Real.rpow_natCast]

theorem normHsRSqN_natCast (n : ℕ) (Ψ : Wf N D) : normHsRSqN (n : ℝ) Ψ = normHsSqN n Ψ := by
  simp only [normHsRSqN, normHsSqN, Real.rpow_natCast]

end QM.ManyBody.Torus
