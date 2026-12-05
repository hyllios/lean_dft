/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import DFT.Lattice.RDMFT.Coleman
import QM.ManyBody.QuasiFreeNumber

/-!
# Quasi-free representability of fixed-number ensemble one-body matrices

## Main results

* `ensembleRepresentable_iff_quasiFree` identifies the ensemble one-body matrices at particle
  number `N` with the gauge-invariant quasi-free one-body matrices at mean number `N`.
* `exists_fixedNumber_quasiFree_iff` characterizes the sharp-number representatives by
  idempotence of the ensemble-representable one-body matrix.
-/

namespace DFT.Lattice.RDMFT

open Matrix QM.ManyBody

variable {M : ℕ}

/-- A one-body density matrix realized by an ensemble in the `N`-particle sector. -/
def EnsembleRepresentable (N : ℕ) (γ : Matrix (Fin M) (Fin M) ℂ) : Prop :=
  ∃ (k : ℕ) (w : Fin k → ℝ) (Ψ : Fin k → Fock M), IsNEnsemble N w Ψ ∧ rdm1Ens w Ψ = γ

/-- Fixed-number ensembles and gauge-invariant quasi-free states at the same mean particle
number realize exactly the same one-body matrices. -/
theorem ensembleRepresentable_iff_quasiFree (N : ℕ) (γ : Matrix (Fin M) (Fin M) ℂ) :
    EnsembleRepresentable N γ ↔
      ∃ ρ : FockOp M, IsGaugeInvariantQuasiFree ρ γ ∧ (ρ * numTot).trace = (N : ℂ) := by
  constructor
  · intro h
    obtain ⟨_, h0, h1, hN⟩ := (coleman γ).mp h
    exact ⟨quasiFree h0.1, isGaugeInvariantQuasiFree_quasiFree h0 h1,
      (trace_quasiFree_numTot h0.1).trans hN⟩
  · rintro ⟨ρ, h, hN⟩
    obtain ⟨h0, h1⟩ := h.pauli
    exact (coleman γ).mpr ⟨h0.1, h0, h1, h.mean.symm.trans hN⟩

/-- A sharp-number gauge-invariant quasi-free representative exists exactly for the
idempotent one-body matrices of fixed-number ensembles. -/
theorem exists_fixedNumber_quasiFree_iff (N : ℕ) (γ : Matrix (Fin M) (Fin M) ℂ) :
    (∃ ρ : FockOp M, IsGaugeInvariantQuasiFree ρ γ ∧ numTot * ρ = (N : ℂ) • ρ) ↔
      EnsembleRepresentable N γ ∧ γ * γ = γ := by
  constructor
  · rintro ⟨ρ, h, hsharp⟩
    have hmean : (ρ * numTot).trace = (N : ℂ) := by
      rw [trace_mul_comm, hsharp, trace_smul, h.trace_one, smul_eq_mul, mul_one]
    exact ⟨(ensembleRepresentable_iff_quasiFree N γ).mpr ⟨ρ, h, hmean⟩,
      (h.fixedNumber_iff (h.mean.symm.trans hmean)).mp hsharp⟩
  · rintro ⟨hE, hid⟩
    obtain ⟨ρ, h, hmean⟩ := (ensembleRepresentable_iff_quasiFree N γ).mp hE
    exact ⟨ρ, h, (h.fixedNumber_iff (h.mean.symm.trans hmean)).mpr hid⟩

end DFT.Lattice.RDMFT
