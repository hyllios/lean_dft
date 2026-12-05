/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.GroundState.SlaterMarginal
import DFT.Continuum.Torus.GroundState.ManyParticleForm

/-!
# Exact kinetic energy of a periodic Slater determinant

## Main results

* `spinless_slater_kinetic` sums the occupied one-body kinetic energies for an
  arbitrary orthonormal family in the periodic Sobolev form domain.
-/

noncomputable section

namespace DFT.Continuum.Torus.GroundState

open MeasureTheory UnitAddTorus ForMathlib QM.ManyBody.Torus.Ring DFT.Continuum.Line.GroundState
open scoped ComplexConjugate

theorem spinless_slater_kinetic {n : ℕ} (f d : Fin (n + 1) → CircleL2)
    (ho : Orthonormal ℂ f) (hd : ∀ i k, fourierCoeff (d i) k =
      2 * Real.pi * Complex.I * k * fourierCoeff (f i) k) :
    ∃ h : MemWs 1 (ringSlater f),
      spinorKinetic (fun _ : Unit => ringSlater f) (fun _ => h) = ∑ i, ‖d i‖ ^ 2 := by
  classical
  let G (j : Fin (n + 1)) (σ : Equiv.Perm (Fin (n + 1))) :=
    orbitalProduct (Function.update (f ∘ σ) j (d (σ j)))
  let v (j : Fin (n + 1)) := ∑ σ, slaterWeight σ • G j σ
  have dv (j) : HasWeakDeriv j (ringSlater f) (v j) := ringSlater_hasWeakDeriv f d hd j
  let h := memWs_one_of_partials (fun j => ⟨v j, dv j⟩)
  refine ⟨h, ?_⟩
  have normG (j σ) : ‖G j σ‖ ^ 2 = ‖d (σ j)‖ ^ 2 := by
    dsimp only [G]
    rw [orbitalProduct_norm_sq, Finset.prod_eq_single j]
    · simp
    · intro i _ hi
      simp [Function.update_of_ne hi, ho.1]
    · simp
  have orth (j σ τ) (hne : σ ≠ τ) : inner ℂ (G j σ) (G j τ) = 0 := by
    obtain ⟨i, hij, hi⟩ : ∃ i, i ≠ j ∧ σ i ≠ τ i := by
      by_contra! h
      exact hne (perm_eq_of_agree j h)
    unfold G
    rw [orbitalProduct_inner]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by
      simpa [Function.update_of_ne hij] using ho.inner_eq_zero hi)
  have nv (j) : ‖v j‖ ^ 2 = ∑ σ, ‖slaterWeight σ‖ ^ 2 * ‖d (σ j)‖ ^ 2 := by
    let B (σ : Equiv.Perm (Fin (n + 1))) := slaterWeight σ • G j σ
    change ‖∑ σ, B σ‖ ^ 2 = _
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner, map_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [inner_sum, Finset.sum_eq_single σ]
    · rw [inner_self_eq_norm_sq]
      dsimp only [B]
      rw [norm_smul, mul_pow, normG]
    · intro τ _ hne
      simp [B, inner_smul_left, inner_smul_right, orth j σ τ hne.symm]
    · simp
  have der (j) : (h (Pi.single j 1) (by simp)).choose = v j :=
    ((hasWeakDerivMulti_single _ _ _).mp ((h _ (by simp)).choose_spec)).unique (dv j)
  simp only [spinorKinetic, Fintype.sum_unique, der, nv]
  exact slaterWeight_average (fun i => ‖d i‖ ^ 2)

end DFT.Continuum.Torus.GroundState
