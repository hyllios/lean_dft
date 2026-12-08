import QM.ManyBody.Lattice.Hubbard

/-!
# Acceptance (lean_dft#5, K1 milestone 1): the Hubbard model, its sectors and ground spaces

Specification: `SPEC.md` §2–§3. The definitions must be exactly the ones of `SPEC.md` (checked by
`rfl`); every theorem must be provided under the given name with the given explicit arguments.
-/

open QM.ManyBody Matrix

variable {M : ℕ}

/-! ### The definitions, verbatim -/

example (t : Matrix (Fin M) (Fin M) ℝ) (U : Fin M → ℝ) :
    hubbardHam t U = spinOneBody (t.map ((↑) : ℝ → ℂ)) (t.map ((↑) : ℝ → ℂ)) +
      ∑ x, (U x : ℂ) • (num (upM x) * num (dnM x)) := rfl

example (t : Matrix (Fin M) (Fin M) ℝ) (U : Fin M → ℝ) :
    hubbardHamPH t U = spinOneBody (t.map ((↑) : ℝ → ℂ)) (t.map ((↑) : ℝ → ℂ)) +
      ∑ x, (U x : ℂ) • ((num (upM x) - (2⁻¹ : ℂ) • 1) * (num (dnM x) - (2⁻¹ : ℂ) • 1)) := rfl

example : (numUp : FockOp (M + M)) = ∑ x, num (upM x) := rfl

example : (numDn : FockOp (M + M)) = ∑ x, num (dnM x) := rfl

example (K N : ℕ) :
    numSector K N = Module.End.eigenspace (toFockCLM (numTot : FockOp K)).toLinearMap (N : ℂ) :=
  rfl

example (a b : ℕ) :
    upDnSector M a b =
      Module.End.eigenspace (toFockCLM (numUp : FockOp (M + M))).toLinearMap (a : ℂ) ⊓
        Module.End.eigenspace (toFockCLM (numDn : FockOp (M + M))).toLinearMap (b : ℂ) := rfl

example {K : ℕ} (H : FockOp K) (S : Submodule ℂ (Fock K)) (E : ℝ) :
    IsGroundEnergyOn H S E ↔
      (∀ Φ ∈ S, E * ‖Φ‖ ^ 2 ≤ (inner ℂ Φ (toFockCLM H Φ)).re) ∧
        ∃ Ψ ∈ S, Ψ ≠ 0 ∧ toFockCLM H Ψ = (E : ℂ) • Ψ := Iff.rfl

example {K : ℕ} (H : FockOp K) (S : Submodule ℂ (Fock K)) (E : ℝ) :
    eigenspaceOn H S E = S ⊓ Module.End.eigenspace (toFockCLM H).toLinearMap (E : ℂ) := rfl

example (n : ℕ) (Ψ : Fock (M + M)) (α β : Conf M n) :
    coeffMat n Ψ α β = Ψ (spinConf α.1 β.1) := rfl

/-! ### Hermiticity, the two forms of the interaction, the existing `hubbardOp` -/

example {t : Matrix (Fin M) (Fin M) ℝ} (ht : t.IsSymm) (U : Fin M → ℝ) :
    (hubbardHam t U).IsHermitian := hubbardHam_isHermitian ht U

example {t : Matrix (Fin M) (Fin M) ℝ} (ht : t.IsSymm) (U : Fin M → ℝ) :
    (hubbardHamPH t U).IsHermitian := hubbardHamPH_isHermitian ht U

/-- Constant `U`: the new Hamiltonian is the existing `spinOneBody + hubbardOp U`. -/
example (t : Matrix (Fin M) (Fin M) ℝ) (U : ℝ) :
    hubbardHam t (fun _ => U) =
      spinOneBody (t.map ((↑) : ℝ → ℂ)) (t.map ((↑) : ℝ → ℂ)) + hubbardOp (U : ℂ) :=
  hubbardHam_const t U

/-- `Σ U_x (n↑ - ½)(n↓ - ½) = Σ U_x n↑ n↓ - Σ (U_x/2)(n↑ + n↓) + (Σ U_x)/4`. -/
example (t : Matrix (Fin M) (Fin M) ℝ) (U : Fin M → ℝ) :
    hubbardHamPH t U =
      hubbardHam (t - diagonal fun x => U x / 2) U + (((∑ x, U x) / 4 : ℝ) : ℂ) • 1 :=
  hubbardHamPH_eq t U

/-! ### Sectors as supports -/

example {K N : ℕ} {Ψ : Fock K} : Ψ ∈ numSector K N ↔ ∀ s, Ψ s ≠ 0 → s.card = N :=
  mem_numSector_iff

example {a b : ℕ} {Ψ : Fock (M + M)} :
    Ψ ∈ upDnSector M a b ↔ ∀ w, Ψ w ≠ 0 → (upPart w).card = a ∧ (dnPart w).card = b :=
  mem_upDnSector_iff
