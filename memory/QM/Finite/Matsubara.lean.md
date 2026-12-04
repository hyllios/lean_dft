# memory: QM/Finite/Matsubara.lean

## Purpose
Implements the finite-dimensional Matsubara (imaginary-time) formalism (roadmap C4, `SPEC.md` §2–§5) in namespace `QM.Finite` for any Hermitian matrix `K : Matrix d d ℂ`, inverse temperature `β : ℝ`, and arbitrary statistics factor `ζ : ℂ`.
- Verbatim definitions (checked by `rfl`): `heisIm`, `matsubaraGreen`, `matsubaraTransform`, `fermionFreq`, `bosonFreq`.
- M1–M3: `heisIm_eq_exp`, `heisIm_zero`, `heisIm_add`, `matsubaraGreen_sub_beta`, `tendsto_matsubaraGreen_nhdsLT_zero`, `matsubaraGreen_zero`, `tendsto_matsubaraGreen_jump`, `cexp_fermionFreq`, `cexp_bosonFreq`, `fermionFreq_ne_zero`, `fermionFreq_neg_sub_one`, `bosonFreq_neg`.
- M4–M5: `matsubaraTransform_eq_sum` (Lehmann form for `ω ≠ 0` with `e^{iωβ} = ζ`), `tendsto_mul_matsubaraTransform` (`iω G(iω) → ⟨AB⟩ - ζ⟨BA⟩`).
- M6–M7: `tendsto_sum_inv_fermionFreq` (`β⁻¹ Σ_{[-N,N)} (iω_n - ε)⁻¹ → f(ε) - 1/2`), `tendsto_sum_matsubaraTransform` (`β⁻¹ Σ_{[-N,N)} G(iω_n) → (⟨BA⟩ - ⟨AB⟩)/2`).

## Invariants & Conventions
- Units `ħ = k_B = 1`. `A(τ) = heisC K (-(I * τ)) A = e^{τK} A e^{-τK}`.
- Equal-time convention: `G(0)` uses the `0 ≤ τ` branch (`-⟨AB⟩`), so `G(0) - G(0⁻) = -(⟨AB⟩ - ζ⟨BA⟩)`.
- No `[Nonempty d]` hypothesis: `prob_balance` and detailed balance hold even when `Z = 0`.
- Matsubara sums use symmetric partial sums `Finset.Ico (-(N : ℤ)) N` (pairing `ω_n` and `ω_{-n-1} = -ω_n`) without a convergence factor `e^{iω_n 0⁺}`, yielding `f(ε) - 1/2`.
- Namespace follows the folder (`QM.Finite`, per `docs/ARCHITECTURE.md` and `docs/AGENTS.md` §5); no deprecation aliases exist under bare `QM`.
- Layering: lives in `QM/Finite`; imports `ForMathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent` and `QM.Finite.GibbsVariational`; must never import `QM/ManyBody` or `QM/Green`.

## Decisions & Reasons
- Uses `Complex.tendsto_sum_Ico_inv_sub_int` (from `ForMathlib`) and `Complex.cot_pi_eq_exp_ratio` with `x = -1/2 - (βε/(2π))i ∈ integerComplement`, where `e^{2πix} = -e^{βε}`.
- Exports `fermionFreq_ne_zero` (for `β ≠ 0`), `matsubaraGreen_zero`, `tendsto_matsubaraGreen_jump`, `fermionFreq_neg_sub_one`, and `bosonFreq_neg` so downstream Fock-space sanity checks in `QM/Green/Matsubara.lean` reuse them directly.

## Pitfalls
- The five definitions are verified by `rfl` and M1–M7 signatures by positional calls in `tests/acceptance/Matsubara*.lean`; do not change bodies or binder explicitness.
- `matsubaraGreen_sub_beta` requires strict `0 < τ` and `τ < β` (fails at `τ = β` where `G(0) ≠ G(0⁻)`).
- Bosonic `ω = 0` is excluded from M4/M5 because degenerate `E_k = E_l` terms contribute `-β p_k A_kl B_lk`, whereas Lean's `x / 0 = 0` drops them.
