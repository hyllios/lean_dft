# memory: CONVENTIONS.md

## Purpose
Sign and normalization conventions for the Matsubara work (lean_dft#1): units (ħ = k_B = 1), Gibbs state
and thermal averages, imaginary-time Heisenberg picture A(τ) = e^{τK}Ae^{-τK}, G(τ) = -⟨T_τ A(τ)B⟩ with
statistics factor ζ, transform ∫_0^β e^{iωτ}G, Matsubara frequencies, Fermi function, retarded vs
Matsubara evolution, Lean spelling rules (Complex.exp vs NormedSpace.exp, casts, associativity).

## Invariants & Conventions
- Equal-time value G(0) = -⟨AB⟩ (τ ≥ 0 branch); G(0⁻) = -ζ⟨BA⟩.
- Matsubara function evolves with K = H - μN̂; `greenState` evolves with H: poles shift by μ.
- Matrix elements antilinear in the left slot: star (ofLp φ) ⬝ᵥ (A *ᵥ ofLp ψ).
- Repository many-body conventions (γ_ij = ⟨c_i† c_j⟩, JW signs) are restated, not changed.

## Decisions & Reasons
- Followed Fetter–Walecka / Bruus–Flensberg signs so that the free mode gives 1/(iω_n - ε) (checked
  numerically and in the held-out free-mode test).
- Kept the repo's `fermi β μ x = f(x - μ)` and defined f(ε) without μ here to avoid double shifts.

## Pitfalls
- A(τ)† = A†(-τ), not A†(τ).
- Fermionic sums without e^{iω_n0⁺} converge (symmetrically) to f - 1/2.
