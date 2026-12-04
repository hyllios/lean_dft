# memory: SPEC.md

## Purpose
Specification of the current arena work item, lean_dft#1: roadmap C4, the Matsubara formalism in finite
dimensions. Fixes verbatim Lean definitions (`QM.Finite.heisIm`, `matsubaraGreen`, `matsubaraTransform`,
`fermionFreq`, `bosonFreq`) and the statements M1–M8:
- M1 `heisIm_eq_exp`, `heisIm_zero`, `heisIm_add`; M2 `matsubaraGreen_sub_beta` (G(τ-β) = ζG(τ), 0<τ<β),
  `tendsto_matsubaraGreen_nhdsLT_zero` (G(0⁻) = -ζ⟨BA⟩); M3 `cexp_fermionFreq`, `cexp_bosonFreq`;
- M4 `matsubaraTransform_eq_sum` (Lehmann, any eigenbasis, any ζ with e^{iωβ}=ζ, ω≠0);
  M5 `tendsto_mul_matsubaraTransform` (iωG → ⟨AB⟩-ζ⟨BA⟩ along any Matsubara sequence, |ω_n|→∞);
- M6 `tendsto_sum_inv_fermionFreq` (β⁻¹Σ_{[-N,N)} 1/(iω_n-ε) → f(ε)-1/2); M7 `tendsto_sum_matsubaraTransform`;
- M8 `QM.Green.matsubaraTransform_eq_greenState` (G^M(iω_n) = greenState at μ+iω_n, n : ℕ, H number-conserving).
Modules: `QM/Finite/Matsubara.lean` (ns `QM.Finite`), `QM/Green/Matsubara.lean` (ns `QM.Green`).

## Invariants & Conventions
- lean_dft#4: the M1–M7 API lives in namespace `QM.Finite` (as merged in lean_dft#1); SPEC.md now says so
  everywhere (§1 table and layering note, §2, §3, §6 `open QM.Finite QM.ManyBody`).
- ζ is an arbitrary complex number in the definitions; physical cases ±1. G(0) is the τ ≥ 0 branch.
- Statements must stay byte-identical to `tests/acceptance/*.lean` and to the held-out restatements
  (held-out files restate M4/M5 with the exact text and prove them by the Builder's names).
- Every spec claim was checked numerically (scratch scripts check_matsubara.py, check_bridge.py) and
  type-checked against a sorry-mock on main 8364202.

## Decisions & Reasons
- Issue #1 had no description: chose C4, the roadmap's next step not needing human input (ROADMAP §4 step 2).
- Matrix-level generality (any Hermitian K, any A, B) so fermions and bosons share one API; the Fock-space
  link is a single theorem (M8) to the existing retarded `greenState` (ties C4 to C1).
- Matsubara condition `e^{iωβ}=ζ` instead of fixed frequency lists in M4/M5: covers both statistics
  and negative frequencies; held-out tests exploit this.
- No `Nonempty` hypotheses: `gibbs_eq_sum` needs none and p_k e^{β(E_k-E_l)} = p_l holds even if Z = 0.
- Symmetric sums over `Finset.Ico (-N) N` because the series are conditionally convergent.
- Excluded the bosonic ω = 0 (degenerate terms give -β p_k A_kl B_lk; formula with x/0 = 0 is wrong).

## Pitfalls
- M2 periodicity fails at τ = β (G(0) ≠ G(0⁻)); keep the strict inequalities.
- M8 needs `IsNumConserving H` and n : ℕ (ω_n > 0, Im z > 0); negative n would need the advanced function.
- `greenState` evolves with H, the Matsubara function with H - μN̂: the shift z = μ + iω_n is essential.
- Without a convergence factor the fermionic sum gives f - 1/2, not f.
