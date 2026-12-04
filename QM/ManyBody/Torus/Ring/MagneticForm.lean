/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import QM.ManyBody.Torus.Ring.GaugeCurrent
import QM.ManyBody.Torus.Ring.GaugeTime

/-!
# Magnetic kinetic form on the unit ring

The magnetic momentum acts on each particle coordinate of an H¹ state.
The vector potential includes the charge and the particle mass is one.

## Main results

* `gaugeState_memWs_one` proves that a periodic C¹ phase preserves H¹.
* `magneticKineticForm_gauge` proves invariance under the simultaneous phase
  transformation of the state and gradient shift of the vector potential.
-/

namespace QM.ManyBody.Torus.Ring

open Complex ForMathlib UnitAddTorus MeasureTheory

variable {N : ℕ} {ψ : TorusL2 (Fin N × Fin 1)}

/-- The unique L² weak derivative in particle coordinate `j` of an H¹ state. -/
noncomputable def ringGradient (hψ : MemWs 1 ψ) (j : Fin N) : TorusL2 (Fin N × Fin 1) :=
  (hψ (Pi.single (j, 0) 1) (by simp)).choose

theorem ringGradient_spec (hψ : MemWs 1 ψ) (j : Fin N) :
    HasWeakDerivMulti (Pi.single (j, 0) 1) ψ (ringGradient hψ j) :=
  (hψ (Pi.single (j, 0) 1) (by simp)).choose_spec

/-- Multiplication by a periodic C¹ phase preserves the weak H¹ form domain. -/
theorem gaugeState_memWs_one (χ β : C(UnitAddTorus (Fin 1), ℝ))
    (hχ : ∀ s, HasDerivAt (fun z => χ (coordinate z)) (β (coordinate s)) s)
    (hψ : MemWs 1 ψ) : MemWs 1 (gaugeState χ ψ) := by
  intro α hα
  rcases Nat.eq_zero_or_pos (∑ i, α i) with hzero | hpos
  · have hz : α = 0 := funext fun i => Nat.eq_zero_of_le_zero
      (hzero ▸ Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    subst α
    exact ⟨_, (hasWeakDerivMulti_zero _ _).mpr rfl⟩
  · have hone : ∑ i, α i = 1 := by omega
    obtain ⟨⟨j, a⟩, he⟩ := (Finsupp.sum_eq_one_iff _).mp
      ((Finsupp.equivFunOnFinite_symm_sum α).trans hone)
    have hs : α = Pi.single (j, a) 1 :=
      (congrArg DFunLike.coe he).trans (Finsupp.single_eq_pi_single _ _)
    subst α
    fin_cases a
    obtain ⟨v, hv, _⟩ := gaugeState_gradient χ β hχ j (ringGradient_spec hψ j)
    exact ⟨v, hv⟩

private def particleField (A : C(UnitAddTorus (Fin 1), ℝ)) (j : Fin N) :
    C(UnitAddTorus (Fin N × Fin 1), ℂ) :=
  ⟨fun y => (A (proj j y) : ℂ), continuous_ofReal.comp (A.continuous.comp (continuous_proj j))⟩

/-- The minimally coupled momentum `-i ∂ⱼ - A(xⱼ)` on the form domain. -/
noncomputable def magneticMomentum (A : C(UnitAddTorus (Fin 1), ℝ)) (hψ : MemWs 1 ψ)
    (j : Fin N) : TorusL2 (Fin N × Fin 1) :=
  (-I) • ringGradient hψ j - fieldAction N (particleField A j) ψ

private theorem magneticMomentum_ae (A : C(UnitAddTorus (Fin 1), ℝ)) (hψ : MemWs 1 ψ)
    (j : Fin N) : ⇑(magneticMomentum A hψ j) =ᵐ[torusMeasure (Fin N × Fin 1)]
      fun y => -I * ringGradient hψ j y - (A (proj j y) : ℂ) * ψ y := by
  exact (Lp.coeFn_sub _ _).trans ((Lp.coeFn_smul (-I) (ringGradient hψ j)).sub
    (fieldAction_ae (particleField A j) ψ))

/-- The gauge phase intertwines each weak magnetic momentum with the shifted one. -/
theorem magneticMomentum_gauge (A χ β : C(UnitAddTorus (Fin 1), ℝ))
    (hχ : ∀ s, HasDerivAt (fun z => χ (coordinate z)) (β (coordinate s)) s)
    (hψ : MemWs 1 ψ) (j : Fin N) :
    magneticMomentum (A + β) (gaugeState_memWs_one χ β hχ hψ) j =
      gaugeState χ (magneticMomentum A hψ j) := by
  let hu := gaugeState_memWs_one χ β hχ hψ
  obtain ⟨v, hv, hgrad⟩ := gaugeState_gradient χ β hχ j (ringGradient_spec hψ j)
  rw [hv.unique (ringGradient_spec hu j)] at hgrad
  apply Lp.ext
  filter_upwards [magneticMomentum_ae (A + β) hu j, hgrad, gaugeState_ae χ ψ,
    gaugeState_ae χ (magneticMomentum A hψ j), magneticMomentum_ae A hψ j]
    with y hm hg hu' hphase hp
  change gaugeState χ ψ y = phaseMultiplier χ y * ψ y at hu'
  change gaugeState χ (magneticMomentum A hψ j) y =
    phaseMultiplier χ y * magneticMomentum A hψ j y at hphase
  rw [hm, hg, hu', hphase, hp, ContinuousMap.add_apply, ofReal_add]
  linear_combination -(phaseMultiplier χ y * (β (proj j y) : ℂ) * ψ y) * I_sq

/-- Half the sum of the squared L² norms of the particle magnetic momenta. -/
noncomputable def magneticKineticForm (A : C(UnitAddTorus (Fin 1), ℝ)) (hψ : MemWs 1 ψ) : ℝ :=
  (∑ j, ‖magneticMomentum A hψ j‖ ^ 2) / 2

/-- Invariance of the magnetic kinetic energy form on the many-body ring. -/
theorem magneticKineticForm_gauge (A χ β : C(UnitAddTorus (Fin 1), ℝ))
    (hχ : ∀ s, HasDerivAt (fun z => χ (coordinate z)) (β (coordinate s)) s)
    (hψ : MemWs 1 ψ) :
    magneticKineticForm (A + β) (gaugeState_memWs_one χ β hχ hψ) = magneticKineticForm A hψ := by
  simp only [magneticKineticForm, magneticMomentum_gauge A χ β hχ hψ, gaugeState_norm]

end QM.ManyBody.Torus.Ring
