/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import DFT.Scope.Purification

/-!
# Purification at fixed ensemble weights

A pure state on two copies of a finite-dimensional system has isospectral marginals.
Conversely, an ensemble can be purified with any prescribed isospectral auxiliary density.
Equality of characteristic polynomials records multiplicities, including zero weights.

## Main results

* `exists_purification_marginals_iff` characterizes pairs of density matrices that are
  marginals of one pure state.
* `purify_weightedFunctional` identifies the ensemble functional at fixed weights with
  the pure constrained search at a fixed auxiliary density (Wang–Liebert–Penz–Schilling, §VII.C).
-/

namespace DFT.Scope

open Matrix Set RCLike
open scoped Kronecker ComplexOrder

variable {𝕜 d m : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]

/-- Partial trace over the system, leaving the auxiliary density matrix. -/
def auxMarginal (Ψ : d × d → 𝕜) : Matrix d d 𝕜 := ptrace (Ψ ∘ Prod.swap)

omit [DecidableEq d] in
private lemma ptrace_uncurry (X : Matrix d d 𝕜) :
    ptrace (Function.uncurry X) = X * Xᴴ := by
  ext i j
  simp [ptrace, Matrix.mul_apply, vecMulVec, Function.uncurry]

omit [DecidableEq d] in
private lemma auxMarginal_uncurry (X : Matrix d d 𝕜) :
    auxMarginal (Function.uncurry X) = (Xᴴ * X)ᵀ := by
  ext i j
  simp [auxMarginal, ptrace, Matrix.mul_apply, vecMulVec, Function.uncurry, mul_comm]

private lemma marginals_charpoly (Ψ : d × d → 𝕜) :
    (ptrace Ψ).charpoly = (auxMarginal Ψ).charpoly := by
  let X : Matrix d d 𝕜 := fun a b => Ψ (a, b)
  change (ptrace (Function.uncurry X)).charpoly = (auxMarginal (Function.uncurry X)).charpoly
  rw [ptrace_uncurry, auxMarginal_uncurry, charpoly_transpose, charpoly_mul_comm]

omit [DecidableEq d] in
private lemma trace_ptrace (Ψ : d × d → 𝕜) :
    (ptrace Ψ).trace = star Ψ ⬝ᵥ Ψ := by
  simp only [ptrace, trace_sum, trace_vecMulVec, dotProduct, Fintype.sum_prod_type, Pi.star_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Two density matrices on equal-dimensional spaces are marginals of one pure state
exactly when their spectra agree with multiplicity. -/
theorem exists_purification_marginals_iff {Γ ν : Matrix d d 𝕜}
    (hΓ : Γ ∈ densMats) (hν : ν ∈ densMats) :
    (∃ Ψ ∈ unitVecs, ptrace Ψ = Γ ∧ auxMarginal Ψ = ν) ↔ Γ.charpoly = ν.charpoly := by
  constructor
  · rintro ⟨Ψ, _, rfl, rfl⟩
    exact marginals_charpoly Ψ
  intro hspec
  have hG := hΓ.1.isHermitian
  have hT := hν.1.isHermitian.transpose
  have he : hG.eigenvalues = hT.eigenvalues :=
    (hG.eigenvalues_eq_eigenvalues_iff hT).mpr (by rwa [charpoly_transpose])
  let U : Matrix d d 𝕜 := hG.eigenvectorUnitary
  let V : Matrix d d 𝕜 := hT.eigenvectorUnitary
  let D : Matrix d d 𝕜 := diagonal fun i => (Real.sqrt (hG.eigenvalues i) : 𝕜)
  have hU : Uᴴ * U = 1 := (mem_unitaryGroup_iff').mp hG.eigenvectorUnitary.2
  have hV : Vᴴ * V = 1 := (mem_unitaryGroup_iff').mp hT.eigenvectorUnitary.2
  have hD : Dᴴ = D := by simp [D]
  have hDD : D * D = diagonal (ofReal ∘ hG.eigenvalues) := by
    unfold D
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    change (↑(Real.sqrt (hG.eigenvalues i)) : 𝕜) * ↑(Real.sqrt (hG.eigenvalues i)) = _
    rw [← ofReal_mul, ← sq, Real.sq_sqrt (hΓ.1.eigenvalues_nonneg i)]
    rfl
  let X := U * D * Vᴴ
  have hleft : X * Xᴴ = Γ := by
    calc
      _ = U * (D * D) * Uᴴ := by
        simp only [X, conjTranspose_mul, conjTranspose_conjTranspose, hD]
        simp only [mul_assoc]
        rw [← mul_assoc Vᴴ V, hV, one_mul]
      _ = Γ := by rw [hDD]; exact (hG.spectral_theorem).symm
  have hright : Xᴴ * X = νᵀ := by
    calc
      _ = V * (D * D) * Vᴴ := by
        simp only [X, conjTranspose_mul, conjTranspose_conjTranspose, hD]
        simp only [mul_assoc]
        rw [← mul_assoc Uᴴ U, hU, one_mul]
      _ = νᵀ := by rw [hDD, he]; exact (hT.spectral_theorem).symm
  have hsys : ptrace (Function.uncurry X) = Γ := (ptrace_uncurry X).trans hleft
  refine ⟨Function.uncurry X, ?_, hsys, ?_⟩
  · change star _ ⬝ᵥ _ = 1
    rw [← trace_ptrace, hsys, hΓ.2]
  · rw [auxMarginal_uncurry, hright, transpose_transpose]

variable (S : Scope 𝕜 d m)

/-- Constrained search with ensemble weights specified by the spectrum of `ν`. -/
noncomputable def weightedFunctional (ν : Matrix d d 𝕜) (ρ : m → ℝ) : EReal :=
  ⨅ Γ ∈ {Γ ∈ densMats | S.dens Γ = ρ ∧ Γ.charpoly = ν.charpoly}, (trv S.H0 Γ : EReal)

/-- Pure constrained search on the doubled system with auxiliary marginal fixed to `ν`. -/
noncomputable def fixedMarginalFunctional (ν : Matrix d d 𝕜) (ρ : m → ℝ) : EReal :=
  ⨅ Ψ ∈ {Ψ ∈ unitVecs | S.purify.densPure Ψ = ρ ∧ auxMarginal Ψ = ν},
    (expv S.purify.H0 Ψ : EReal)

/-- Fixing the auxiliary marginal purifies the fixed-spectrum ensemble functional at
every observable density, including empty fibres. -/
theorem purify_weightedFunctional {ν : Matrix d d 𝕜} (hν : ν ∈ densMats) :
    S.fixedMarginalFunctional ν = S.weightedFunctional ν := by
  funext ρ
  refine le_antisymm (le_iInf₂ fun Γ hΓ => ?_) (le_iInf₂ fun Ψ hΨ => ?_)
  · obtain ⟨Ψ, hu, hs, ha⟩ := (exists_purification_marginals_iff hΓ.1 hν).mpr hΓ.2.2
    refine (iInf₂_le Ψ ⟨hu, ?_, ha⟩).trans (le_of_eq ?_)
    · rw [← hs]
      simp only [purify, expv_kronecker_one, trv_ptrace]
    · rw [S.purify_densPure, hs, hΓ.2.1]
  · refine (iInf₂_le (ptrace Ψ) ⟨ptrace_mem_densMats hΨ.1, ?_, ?_⟩).trans (le_of_eq ?_)
    · simp only [purify, expv_kronecker_one, trv_ptrace]
    · rw [← S.purify_densPure, hΨ.2.1]
    · rw [marginals_charpoly, hΨ.2.2]

/-- A density incompatible with the prescribed weights has infinite constrained-search energy. -/
theorem weightedFunctional_eq_top_of_empty {ν : Matrix d d 𝕜} {ρ : m → ℝ}
    (hempty : ¬ ∃ Γ ∈ densMats, S.dens Γ = ρ ∧ Γ.charpoly = ν.charpoly) :
    S.weightedFunctional ν ρ = ⊤ := by
  apply top_unique
  exact le_iInf₂ fun Γ hΓ => (hempty ⟨Γ, hΓ.1, hΓ.2⟩).elim

end DFT.Scope
