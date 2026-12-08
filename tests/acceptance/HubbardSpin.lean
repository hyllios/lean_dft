import QM.ManyBody.Lattice.Hubbard

/-!
# Acceptance (lean_dft#5, K1 milestone 1): spin operators and conservation laws

Specification: `SPEC.md` §2–§3. `S⁺ = Σ c†_{x↑} c_{x↓}`, `S⁻ = Σ c†_{x↓} c_{x↑}`,
`S^z = ½(N↑ - N↓)`, `S² = ½(S⁺S⁻ + S⁻S⁺) + (S^z)²`. The Hubbard Hamiltonian conserves `N↑`, `N↓`
and commutes with `S^±` and `S²` for every hopping matrix and every `U` (no symmetry assumed).
-/

open QM.ManyBody Matrix

variable {M : ℕ}

/-! ### The definitions, verbatim -/

example : (spinPlus : FockOp (M + M)) = ∑ x, cre (upM x) * ann (dnM x) := rfl

example : (spinMinus : FockOp (M + M)) = ∑ x, cre (dnM x) * ann (upM x) := rfl

example : (spinZ : FockOp (M + M)) = (2⁻¹ : ℂ) • (numUp - numDn) := rfl

example : (spinSq : FockOp (M + M)) =
    (2⁻¹ : ℂ) • (spinPlus * spinMinus + spinMinus * spinPlus) + spinZ * spinZ := rfl

/-! ### The spin algebra -/

example : (numTot : FockOp (M + M)) = numUp + numDn := numTot_eq_numUp_add_numDn

example : (spinZ : FockOp (M + M)).IsHermitian := spinZ_isHermitian

example : (spinMinus : FockOp (M + M)) = spinPlusᴴ := spinMinus_eq_conjTranspose

/-- `[S⁺, S⁻] = 2 S^z`. -/
example : spinPlus * spinMinus - spinMinus * spinPlus = (2 : ℂ) • (spinZ : FockOp (M + M)) :=
  spinPlus_mul_spinMinus_sub

/-- `S² = S⁻S⁺ + S^z(S^z + 1)`. -/
example : (spinSq : FockOp (M + M)) = spinMinus * spinPlus + spinZ * spinZ + spinZ := spinSq_eq

/-! ### Conservation laws (any real `t`, any `U`) -/

example (t : Matrix (Fin M) (Fin M) ℝ) (U : Fin M → ℝ) : Commute (hubbardHam t U) numUp :=
  hubbardHam_commute_numUp t U

example (t : Matrix (Fin M) (Fin M) ℝ) (U : Fin M → ℝ) : Commute (hubbardHam t U) numDn :=
  hubbardHam_commute_numDn t U

example (t : Matrix (Fin M) (Fin M) ℝ) (U : Fin M → ℝ) : Commute (hubbardHam t U) spinPlus :=
  hubbardHam_commute_spinPlus t U

example (t : Matrix (Fin M) (Fin M) ℝ) (U : Fin M → ℝ) : Commute (hubbardHam t U) spinMinus :=
  hubbardHam_commute_spinMinus t U

example (t : Matrix (Fin M) (Fin M) ℝ) (U : Fin M → ℝ) : Commute (hubbardHam t U) spinSq :=
  hubbardHam_commute_spinSq t U
