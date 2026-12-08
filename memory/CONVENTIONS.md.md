# memory: CONVENTIONS.md

## Purpose
Sign and normalization conventions. §A (lean_dft#5, Hubbard model / Lieb's theorem): up-first mode order
`upM x = x`, `dnM x = M + x`; Jordan–Wigner signs; `H = Σ t_xy c†c + Σ U_x n↑n↓` (no minus in front of t);
PH form; graphs and sublattice sign ε_A; spin operators S^±, S^z, S² (d = 2S); sectors, ground energy,
`coeffMat` W and the sector form `KW + WK + Σ U_x L_x W L_x`; the map `phDn A`.
§§1–5 (lean_dft#1, Matsubara): units ħ = k_B = 1, Gibbs state, imaginary time A(τ) = e^{τK}Ae^{-τK},
G(τ) = -⟨T_τ A(τ)B⟩ with ζ, transform ∫_0^β e^{iωτ}G, frequencies, Fermi function, retarded vs Matsubara.

## Invariants & Conventions
- Describes existing code; never changes it. Statements in SPEC.md must agree with §A.
- `|spinConf u v⟩ = Π_{x∈u} c†_{x↑} Π_{y∈v} c†_{y↓}|0⟩`, increasing order, up operators left.
- Down operators on `tens f g` pick up `(-1)^{|u|}` (`par`); spin-conserving bilinears do not.
- `phDn A` on basis vectors: sign `Π_{x∈vᶜ} (-1)^x ε_A(x)` (product over the NEW down set).
- Equal-time G(0) = -⟨AB⟩ (τ ≥ 0 branch); G(0⁻) = -ζ⟨BA⟩. Matrix elements antilinear on the left.

## Decisions & Reasons
- §A first (current work item), Matsubara sections kept verbatim under their own heading.
- Lieb's sign convention for t (`+Σ t c†c`) kept; physical hopping τ > 0 is t = -τ.
- Matsubara: Fetter–Walecka / Bruus–Flensberg signs so the free mode gives 1/(iω_n - ε).

## Pitfalls
- `n↑n↓` and PH forms differ by a site potential `-½ Σ U_x n_x`: equivalent only for constant U
  (SPEC D1 counterexample).
- "`t` lives on G" has two variants: `hGt` (nonzero on edges; L1–L3) and `htG` (iff; K1, §7).
- A(τ)† = A†(-τ); fermionic sums without e^{iω_n0⁺} converge to f - 1/2.
