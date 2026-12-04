# memory: tests/acceptance/MatsubaraLehmann.lean

## Purpose
Acceptance test (lean_dft#1, SPEC §4): M4 `QM.Finite.matsubaraTransform_eq_sum` (Lehmann form at any frequency
with e^{iωβ} = ζ, ω ≠ 0, in any orthonormal eigenbasis) and M5 `QM.Finite.tendsto_mul_matsubaraTransform`
(iωG(iω) → Tr(ρAB) - ζTr(ρBA) along any sequence of such frequencies with |ω_n| → ∞).

## Invariants & Conventions
- Weights written as real `exp(-βE_k)/Σ_m exp(-βE_m)` cast to ℂ (form of `QM.Finite.gibbs_eq_sum`).
- Denominator `I * ω - ((E l : ℂ) - E k)`; matrix elements `star (ofLp (b k)) ⬝ᵥ (A *ᵥ ofLp (b l))`.

## Decisions & Reasons
- General ζ and general frequency sequences so one theorem covers fermions, bosons, both signs.
- No `Nonempty` instances: the identity holds without them (both sides 0 for empty index types).

## Pitfalls
- Held-out tests restate M4/M5 with this exact text; changing the text here requires changing them too.
- Bosonic ω = 0 deliberately excluded by `hω0`.
