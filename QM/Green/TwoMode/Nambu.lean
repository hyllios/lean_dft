/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import QM.Green.TwoMode.Spectrum

/-!
# Retarded Nambu Green function of a paired orbital

The Nambu field is ordered as (spin-up annihilation, spin-down creation).
The Hamiltonian uses the centered energy ξ (N - 1) and the pairing source
Δ c↑† c↓† plus its adjoint.

## Main results

* `nambuGreen_eq_resolvent` identifies the retarded Fock-space transform in every
  normalized vector state with the two-by-two Bogoliubov–de Gennes resolvent.
* `nambuGreen_entries` gives the normal and anomalous entries for complex pairing.
* `nambuGreen_zero_pairing` gives the particle and hole propagators at zero source.
-/

namespace QM.Green

open Matrix Complex QM.ManyBody MeasureTheory

/-- The two components of the Nambu field in the particle–hole order. -/
noncomputable def nambuField : Fin 2 → FockOp 2 := ![ann 0, cre 1]

/-- The Bogoliubov–de Gennes matrix for a single spinful orbital. -/
def bdgMatrix (ξ : ℝ) (Δ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(ξ : ℂ), Δ; star Δ, -(ξ : ℂ)]

private lemma bdg_hermitian (ξ : ℝ) (Δ : ℂ) : (bdgMatrix ξ Δ).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bdgMatrix, conjTranspose_apply]

/-- The paired Fock Hamiltonian with the energy origin at single occupancy. -/
noncomputable def pairedHamiltonian (ξ : ℝ) (Δ : ℂ) : FockOp 2 :=
  (ξ : ℂ) • (num 0 + num 1 - 1) + Δ • (cre 0 * cre 1) + star Δ • (ann 1 * ann 0)

/-- Fourier–Laplace transform of the retarded Nambu anticommutator on positive times. -/
noncomputable def nambuGreen (H : FockOp 2) (Ψ : Fock 2) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => ∫ t in Set.Ioi (0 : ℝ), Complex.exp (I * z * t) *
    (-I * inner ℂ Ψ ((heis H t (toFockCLM (nambuField i)) * toFockCLM (nambuField j)ᴴ +
      toFockCLM (nambuField j)ᴴ * heis H t (toFockCLM (nambuField i))) Ψ))

-- Toggling the down-spin occupation leaves the Jordan–Wigner sign of the up mode intact.
private def toggleDown : Equiv.Perm (Finset (Fin 2)) :=
  (Equiv.swap ∅ {1}).trans (Equiv.swap {0} Finset.univ)

private noncomputable def particleHoleDown : FockOp 2 ≃⋆ₐ[ℂ] FockOp 2 :=
  reindexStarAlgEquiv ℂ ℂ toggleDown

private lemma transform_ann (i : Fin 2) : particleHoleDown (ann i) = nambuField i := by
  ext s t
  change ann i (toggleDown.symm s) (toggleDown.symm t) = nambuField i s t
  rcases finset_fin_two s with rfl | rfl | rfl | rfl <;>
    rcases finset_fin_two t with rfl | rfl | rfl | rfl <;> fin_cases i <;>
    simp (config := {decide := true}) [toggleDown, Equiv.swap_apply_def, nambuField,
      ann_apply, cre, jwSign, below]

private lemma transform_cre (i : Fin 2) : particleHoleDown (cre i) = (nambuField i)ᴴ := by
  rw [← transform_ann, ← star_eq_conjTranspose, ← map_star, star_eq_conjTranspose, ann,
    conjTranspose_conjTranspose]

private lemma transform_oneBody (ξ : ℝ) (Δ : ℂ) :
    particleHoleDown (oneBody (bdgMatrix ξ Δ)) = pairedHamiltonian ξ Δ := by
  have hdown := ann_mul_cre_add (1 : Fin 2) 1
  simp only [ite_true] at hdown
  have hd : ann (1 : Fin 2) * cre 1 = 1 - num 1 := eq_sub_of_add_eq hdown
  simp only [oneBody, Fin.sum_univ_two, map_add, map_smul, map_mul, transform_cre, transform_ann]
  simp only [nambuField, cons_val_zero, cons_val_one, ann, conjTranspose_conjTranspose]
  change ((ξ : ℂ) • num 0 + Δ • (cre 0 * cre 1)) +
    (star Δ • (ann 1 * ann 0) + (-(ξ : ℂ)) • (ann 1 * cre 1)) = _
  rw [hd, pairedHamiltonian, neg_smul, smul_sub, smul_sub, smul_add]
  abel

private noncomputable def fieldTransform : (Fock 2 →L[ℂ] Fock 2) ≃⋆ₐ[ℂ] (Fock 2 →L[ℂ] Fock 2) :=
  (toFockCLM.symm.trans particleHoleDown).trans toFockCLM

private lemma transform_clm (A : FockOp 2) :
    fieldTransform (toFockCLM A) = toFockCLM (particleHoleDown A) := by
  simp [fieldTransform]

private lemma transform_evol (H : FockOp 2) (t : ℝ) :
    fieldTransform (evol H t) = evol (particleHoleDown H) t := by
  let := NormedAlgebra.restrictScalars ℚ ℂ (Fock 2 →L[ℂ] Fock 2)
  rw [evol, NormedSpace.map_exp fieldTransform
    fieldTransform.toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional,
    map_smul, transform_clm, evol]

private lemma transform_heis (H A : FockOp 2) (t : ℝ) :
    fieldTransform (heis H t (toFockCLM A)) =
      heis (particleHoleDown H) t (toFockCLM (particleHoleDown A)) := by
  simp only [heis, map_mul, transform_evol, transform_clm]

/-- The frequency-domain retarded Nambu matrix equals the BdG resolvent in the upper half-plane. -/
theorem nambuGreen_eq_resolvent (ξ : ℝ) (Δ : ℂ) {Ψ : Fock 2} (hΨ : ‖Ψ‖ = 1)
    {z : ℂ} (hz : 0 < z.im) :
    nambuGreen (pairedHamiltonian ξ Δ) Ψ z = (z • 1 - bdgMatrix ξ Δ)⁻¹ := by
  let h := bdgMatrix ξ Δ
  have hh : h.IsHermitian := bdg_hermitian ξ Δ
  change _ = greenFree h z
  rw [← greenMat_oneBody hh hΨ hz]
  ext i j
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change _ = Complex.exp (I * z * t) * greenRet (oneBody h) Ψ i j t
  change 0 < t at ht
  rw [greenRet, ite_eq_left ht]
  have hc := heis_ann_anticomm hh i j t
  have htform := congrArg fieldTransform hc
  simp only [map_add, map_mul, annOp, creOp, transform_heis, transform_clm, transform_ann,
    transform_cre, map_smul, map_one] at htform
  rw [show particleHoleDown (oneBody h) = _ from transform_oneBody ξ Δ] at htform
  exact congrArg (fun A : Fock 2 →L[ℂ] Fock 2 => Complex.exp (I * z * t) *
    (-I * inner ℂ Ψ (A Ψ))) (htform.trans hc.symm)

/-- The diagonal and anomalous entries share the denominator z² - ξ² - |Δ|². -/
theorem nambuGreen_entries (ξ : ℝ) (Δ : ℂ) {Ψ : Fock 2} (hΨ : ‖Ψ‖ = 1)
    {z : ℂ} (hz : 0 < z.im) :
    nambuGreen (pairedHamiltonian ξ Δ) Ψ z =
      (z ^ 2 - (ξ : ℂ) ^ 2 - Δ * star Δ)⁻¹ • !![z + ξ, Δ; star Δ, z - ξ] := by
  rw [nambuGreen_eq_resolvent ξ Δ hΨ hz, Matrix.inv_def, Ring.inverse_eq_inv]
  congr 2
  · rw [det_fin_two]
    simp [bdgMatrix]
    ring
  · rw [adjugate_fin_two]
    simp [bdgMatrix]

/-- At zero pairing, the diagonal entries propagate a particle and a hole. -/
theorem nambuGreen_zero_pairing (ξ : ℝ) {Ψ : Fock 2} (hΨ : ‖Ψ‖ = 1) {z : ℂ} (hz : 0 < z.im) :
    nambuGreen (pairedHamiltonian ξ 0) Ψ z = diagonal ![(z - ξ)⁻¹, (z + ξ)⁻¹] := by
  rw [nambuGreen_eq_resolvent ξ 0 hΨ hz]
  apply Matrix.inv_eq_right_inv
  have hsub : z - (ξ : ℂ) ≠ 0 := by
    intro he; have := congrArg Complex.im he; simp at this; linarith
  have hadd : z + (ξ : ℂ) ≠ 0 := by
    intro he; have := congrArg Complex.im he; simp at this; linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bdgMatrix, mul_diagonal, sub_neg_eq_add, hsub, hadd]

end QM.Green
