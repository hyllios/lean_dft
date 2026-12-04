/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Schrodinger.HVZ.Exchange
import QM.ManyBody.Symmetrizer

/-!
# Antisymmetrizing Schwartz trial functions and molecular graph pairs

## Main results

* `antisymmetrize_mem` and `antisymmetrize_eq_self` identify the range of the signed average.
* `antisymmetrize_graph` and `antisymmetrize_schwartzIncl` show that it preserves the Hamiltonian
  graph and the Schwartz core.
-/

open QuantumMechanics QM.Schrodinger.Kato QM.ManyBody MeasureTheory
open SpaceDHilbertSpace SchwartzMap

namespace QM.Schrodinger.HVZ

variable {N K : ℕ}

private theorem exchange_mul (p q : Equiv.Perm (Fin N)) (u : SpaceDHilbertSpace (N * 3)) :
    exchange p (exchange q u) = exchange (p * q) u := by
  have he : (electronPerm q) ∘ (electronPerm p) = (electronPerm (p * q) : _ → _) := by
    funext x
    exact pos_injective fun j ↦ by simp [Equiv.Perm.mul_apply]
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ u) =
    Lp.compMeasurePreserving (electronPerm (p * q)) _ u
  rw [← Lp.compMeasurePreserving_comp_apply]
  simp only [he]

/-- The normalized signed permutation average on spatial wavefunctions. -/
noncomputable def antisymmetrize (N : ℕ) :
    SpaceDHilbertSpace (N * 3) →L[ℂ] SpaceDHilbertSpace (N * 3) :=
  ((N.factorial : ℂ)⁻¹) • ∑ p : Equiv.Perm (Fin N), ((p.sign : ℤ) : ℂ) •
    (exchange p).toContinuousLinearMap

theorem antisymmetrize_apply (u : SpaceDHilbertSpace (N * 3)) :
    antisymmetrize N u = ((N.factorial : ℂ)⁻¹) •
      ∑ p : Equiv.Perm (Fin N), ((p.sign : ℤ) : ℂ) • exchange p u := by
  simp [antisymmetrize]

theorem antisymmetrize_mem (u : SpaceDHilbertSpace (N * 3)) :
    antisymmetrize N u ∈ fermionicSector N := by
  intro p
  rw [antisymmetrize_apply, map_smul, map_sum, smul_comm ((p.sign : ℤ) : ℂ),
    Finset.smul_sum (r := ((p.sign : ℤ) : ℂ))]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft p) _ _ fun q ↦ ?_
  simp only [map_smul, exchange_mul, Equiv.coe_mulLeft, Equiv.Perm.sign_mul, Units.val_mul,
    Int.cast_mul, smul_smul, ← mul_assoc, sign_mul_sign, one_mul]

theorem antisymmetrize_eq_self {u : SpaceDHilbertSpace (N * 3)} (hu : u ∈ fermionicSector N) :
    antisymmetrize N u = u := by
  rw [antisymmetrize_apply]
  simp_rw [hu _, smul_smul, sign_mul_sign, one_smul]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ factorial_ne_zero', one_smul]

/-- Pairing against an antisymmetric state is unchanged by the signed permutation average. -/
theorem inner_antisymmetrize {u : SpaceDHilbertSpace (N * 3)} (hu : u ∈ fermionicSector N)
    (v : SpaceDHilbertSpace (N * 3)) :
    inner ℂ u (antisymmetrize N v) = inner ℂ u v := by
  have he (p : Equiv.Perm (Fin N)) :
      inner ℂ u (((p.sign : ℤ) : ℂ) • exchange p v) = inner ℂ u v := by
    calc
      _ = inner ℂ (((p.sign : ℤ) : ℂ) • u) (exchange p v) := by
        simp [inner_smul_right, inner_smul_left]
      _ = _ := by rw [← hu p, LinearIsometry.inner_map_map]
  rw [antisymmetrize_apply, inner_smul_right, inner_sum]
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc]
  rw [inv_mul_cancel₀ (factorial_ne_zero' (N := N) : (N.factorial : ℂ) ≠ 0), one_mul]

/-- The Schwartz trial function associated to the same signed average. -/
noncomputable def antisymmetricTrial (f : 𝓢(Space (N * 3), ℂ)) : 𝓢(Space (N * 3), ℂ) :=
  ((N.factorial : ℂ)⁻¹) • ∑ p : Equiv.Perm (Fin N), ((p.sign : ℤ) : ℂ) • exchangeSchwartz p f

/-- The signed average acts continuously in the Schwartz topology. -/
theorem continuous_antisymmetricTrial (N : ℕ) :
    Continuous (antisymmetricTrial (N := N)) := by
  exact continuous_const_smul _ |>.comp (continuous_finsetSum _ fun p _ ↦
    (continuous_const_smul _).comp (exchangeSchwartz p).continuous)

/-- Antisymmetrizing a compactly supported trial preserves compact support. -/
theorem hasCompactSupport_antisymmetricTrial {f : 𝓢(Space (N * 3), ℂ)}
    (hf : HasCompactSupport (⇑f)) : HasCompactSupport (⇑(antisymmetricTrial f)) := by
  classical
  have he (p : Equiv.Perm (Fin N)) : HasCompactSupport (⇑(exchangeSchwartz p f)) :=
    hf.comp_homeomorph (electronPerm p).toHomeomorph
  have hsum : ∀ s : Finset (Equiv.Perm (Fin N)),
      HasCompactSupport (⇑(∑ p ∈ s, ((p.sign : ℤ) : ℂ) • exchangeSchwartz p f)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [HasCompactSupport, tsupport]
    | insert p s hp ih =>
      rw [Finset.sum_insert hp]
      exact ((he p).comp_left (smul_zero (((p.sign : ℤ) : ℂ)))).add ih
  exact (hsum Finset.univ).comp_left (smul_zero ((N.factorial : ℂ)⁻¹))

theorem antisymmetrize_schwartzIncl (f : 𝓢(Space (N * 3), ℂ)) :
    antisymmetrize N (schwartzIncl volume f) = schwartzIncl volume (antisymmetricTrial f) := by
  simp [antisymmetrize_apply, antisymmetricTrial, exchange_schwartzIncl]

theorem antisymmetrize_graph (R : Fin K → R3) (Z : Fin K → ℝ)
    {u v : SpaceDHilbertSpace (N * 3)}
    (h : (u, v) ∈ (molecule N R Z).hamiltonianOperator.closure.graph) :
    (antisymmetrize N u, antisymmetrize N v) ∈
      (molecule N R Z).hamiltonianOperator.closure.graph := by
  let G := (molecule N R Z).hamiltonianOperator.closure.graph
  have hsum := G.sum_mem (t := Finset.univ) fun p _ ↦
    G.smul_mem (((p.sign : ℤ) : ℂ)) (exchange_mem_hamiltonian_graph R Z p h)
  simpa only [antisymmetrize_apply, Prod.smul_mk, ← prod_mk_sum] using
    G.smul_mem ((N.factorial : ℂ)⁻¹) hsum

end QM.Schrodinger.HVZ
