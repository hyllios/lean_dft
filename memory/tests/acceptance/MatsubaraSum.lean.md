# memory: tests/acceptance/MatsubaraSum.lean

## Purpose
Acceptance test (lean_dft#1, SPEC §5): M6 `QM.Finite.tendsto_sum_inv_fermionFreq`
(β⁻¹ Σ_{n∈[-N,N)} (iω_n - ε)⁻¹ → (e^{βε}+1)⁻¹ - 1/2) and M7 `QM.Finite.tendsto_sum_matsubaraTransform`
(β⁻¹ Σ_{n∈[-N,N)} G(iω_n) → (Tr(ρBA) - Tr(ρAB))/2 for ζ = -1).

## Invariants & Conventions
- Truncation `Finset.Ico (-(N : ℤ)) N` (pairs ω_n, ω_{-n-1} = -ω_n); N : ℕ → atTop.
- No convergence factor: limit is f - 1/2 (and the mean of G(0⁺), G(0⁻)).

## Decisions & Reasons
- M6 isolated as a scalar theorem (the "Matsubara sum as residue" core) so M7 is linear algebra plus M4.
- Proof route via Mathlib's cot partial fractions at x = -1/2 - iβε/(2π) documented in SPEC §5.
- Numerically checked: β=1, ε=0.7 gives -0.168188 on both sides; M7 on a random 4×4 example.

## Pitfalls
- Other truncations (e.g. [-N, N]) have the same limit but are a different statement; keep Ico.
