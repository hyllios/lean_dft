/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.GroundState.SlaterMarginal
import DFT.Continuum.Torus.GroundState.ManyParticleForm

/-!
# Fully spin-polarized periodic Slater states

## Main results

* `polarized_density` computes the total spin-summed density.
* `polarized_form` controls the kinetic energy in the full periodic spinor form domain.
-/

noncomputable section

namespace DFT.Continuum.Torus.GroundState

open MeasureTheory ForMathlib UnitAddTorus QM.ManyBody.Torus.Ring

variable {n : ℕ} {spin : ℕ}

def polarizedWithSpin {N : ℕ} (u : TorusL2 (Fin N)) (s : Fin N → Fin (spin + 1)) : TorusL2 (Fin N) :=
  if s = 0 then u else 0

def polarizedDetWithSpin {N : ℕ} (a : Fin N → UnitAddCircle → ℂ) (s : Fin N → Fin (spin + 1))
    (x : UnitAddTorus (Fin N)) : ℂ := if s = 0 then ringDet a x else 0

/-- The two-label spinor supported on the all-up configuration. -/
abbrev polarized {N : ℕ} (u : TorusL2 (Fin N)) := polarizedWithSpin (spin := 1) u

/-- The all-up determinant with two spin labels. -/
abbrev polarizedDet {N : ℕ} (a : Fin N → UnitAddCircle → ℂ) := polarizedDetWithSpin (spin := 1) a

theorem polarizedDet_permute {N : ℕ} (a : Fin N → UnitAddCircle → ℂ) (s : Fin N → Fin (spin + 1))
    (x : UnitAddTorus (Fin N)) (σ : Equiv.Perm (Fin N)) :
    polarizedDetWithSpin a (s ∘ σ) (x ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * polarizedDetWithSpin a s x := by
  have he : s ∘ σ = 0 ↔ s = 0 := by
    constructor
    · intro h
      exact funext fun i => by simpa using congrFun h (σ.symm i)
    · rintro rfl; rfl
  by_cases hs : s = 0 <;> simp [polarizedDetWithSpin, he, hs, ringDet_permute]

theorem polarized_ae {N : ℕ} {a : Fin N → UnitAddCircle → ℂ} {f : Fin N → CircleL2}
    (h : ∀ i, ⇑(f i) =ᵐ[AddCircle.haarAddCircle] a i) (s : Fin N → Fin (spin + 1)) :
    ⇑(polarizedWithSpin (ringSlater f) s) =ᵐ[torusMeasure _] polarizedDetWithSpin a s := by
  by_cases hs : s = 0
  · filter_upwards [ringSlater_ae_repr h] with x hx
    simpa [polarizedWithSpin, polarizedDetWithSpin, hs] using hx
  · filter_upwards [Lp.coeFn_zero ℂ 2 (torusMeasure (Fin N))] with x hx
    simp [polarizedWithSpin, polarizedDetWithSpin, hs]

theorem polarized_density (u : TorusL2 (Fin (n + 1))) {q : UnitAddCircle → ℝ}
    (hq : ∀ j, coordMarginal j (fun y => ‖u y‖ ^ 2) =ᵐ[AddCircle.haarAddCircle] q) (spin : ℕ := 1) :
    totalDensity (polarizedWithSpin (spin := spin) u) =ᵐ[AddCircle.haarAddCircle] fun x => (n + 1 : ℕ) * q x := by
  have hz (j : Fin (n + 1)) : coordMarginal j (fun y => ‖(0 : TorusL2 (Fin (n + 1))) y‖ ^ 2)
      =ᵐ[AddCircle.haarAddCircle] fun _ => 0 := by
    exact Filter.Eventually.of_forall fun x => by simp [coordMarginal]
  filter_upwards [ae_all_iff.mpr hq, ae_all_iff.mpr hz] with x hx h0
  unfold totalDensity
  rw [Fintype.sum_prod_type]
  have sub (j : Fin (n + 1)) : (∑ s : Fin (n + 1) → Fin (spin + 1), coordMarginal j
      (fun y => ‖polarizedWithSpin u s y‖ ^ 2) x) = q x := by
    rw [Finset.sum_eq_single (0 : Fin (n + 1) → Fin (spin + 1))]
    · simpa [polarizedWithSpin] using hx j
    · intro s _ hs; simpa [polarizedWithSpin, hs] using h0 j
    · simp
  simp only [sub, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem polarized_form (u : TorusL2 (Fin (n + 1))) {K : ℝ}
    (h : ∀ j, ∃ v, HasWeakDeriv j u v ∧ ‖v‖ ^ 2 ≤ K) (spin : ℕ := 1) :
    ∃ hp : ∀ s, MemWs 1 (polarizedWithSpin (spin := spin) u s), spinorKinetic (polarizedWithSpin u) hp ≤ (n + 1 : ℕ) * K := by
  have hz (j : Fin (n + 1)) : HasWeakDeriv j (0 : TorusL2 (Fin (n + 1))) 0 := by
    apply (hasWeakDeriv_iff _ _ _).mpr
    intro m
    rw [← torusBasis_repr (0 : TorusL2 (Fin (n + 1))) m, map_zero]
    simp
  have hv (s : Fin (n + 1) → Fin (spin + 1)) (j : Fin (n + 1)) :
      ∃ v, HasWeakDeriv j (polarizedWithSpin u s) v ∧ ‖v‖ ^ 2 ≤ if s = 0 then K else 0 := by
    by_cases hs : s = 0
    · simpa [polarizedWithSpin, hs] using h j
    · exact ⟨0, by simpa [polarizedWithSpin, hs] using hz j, by simp [hs]⟩
  let hp (s : Fin (n + 1) → Fin (spin + 1)) := memWs_one_of_partials
    (f := polarizedWithSpin u s) (fun j => ⟨(hv s j).choose, (hv s j).choose_spec.1⟩)
  refine ⟨hp, ?_⟩
  unfold spinorKinetic
  calc
    _ ≤ ∑ _j : Fin (n + 1), ∑ s : Fin (n + 1) → Fin (spin + 1), (if s = 0 then K else 0) := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro s _
      have he := ((hasWeakDerivMulti_single _ _ _).mp ((hp s _ (by simp)).choose_spec)).unique
        (hv s j).choose_spec.1
      rw [he]; exact (hv s j).choose_spec.2
    _ = _ := by simp [nsmul_eq_mul]

end DFT.Continuum.Torus.GroundState
