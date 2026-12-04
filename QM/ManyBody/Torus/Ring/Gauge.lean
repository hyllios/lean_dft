/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import QM.ManyBody.Torus.Position.Density
import QM.ManyBody.Torus.Position.Solution

/-!
# Spatial gauge transformations on the many-body ring

A real periodic one-particle phase acts on a position-space state by the
exponential of its sum over particles. The transformation preserves the physical
density, normalization and exchange symmetry.
-/

open DFT DFT.Continuum DFT.Continuum.Torus DFT.Continuum.Torus.TDDFT

namespace QM.ManyBody.Torus.Ring

open Complex UnitAddTorus ForMathlib Set MeasureTheory Filter

variable {N : ℕ}

/-- The many-body multiplier for a common one-body phase. -/
noncomputable def phaseMultiplier (χ : C(UnitAddTorus (Fin 1), ℝ)) :
    C(UnitAddTorus (Fin N × Fin 1), ℂ) :=
  ⟨fun y => exp (((∑ r, χ (proj r y)) : ℝ) * I), Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_finsetSum _ fun r _ =>
      χ.continuous.comp (continuous_proj r))).mul continuous_const)⟩

theorem phaseMultiplier_norm (χ : C(UnitAddTorus (Fin 1), ℝ))
    (y : UnitAddTorus (Fin N × Fin 1)) : ‖phaseMultiplier χ y‖ = 1 :=
  norm_exp_ofReal_mul_I _

private theorem phase_memLp (χ : C(UnitAddTorus (Fin 1), ℝ)) (ψ : TorusL2 (Fin N × Fin 1)) :
    MemLp (fun y => phaseMultiplier χ y * ψ y) 2 (torusMeasure (Fin N × Fin 1)) :=
  (Lp.memLp ψ).congr_norm ((phaseMultiplier χ).continuous.aestronglyMeasurable.mul
    (Lp.aestronglyMeasurable ψ)) (Eventually.of_forall fun y => by simp [phaseMultiplier_norm])

/-- Multiplication of the physical state by exp(i Σᵣ χ(xᵣ)). -/
noncomputable def gaugeState (χ : C(UnitAddTorus (Fin 1), ℝ)) (ψ : TorusL2 (Fin N × Fin 1)) : TorusL2 (Fin N × Fin 1) :=
  (phase_memLp χ ψ).toLp _

theorem gaugeState_ae (χ : C(UnitAddTorus (Fin 1), ℝ)) (ψ : TorusL2 (Fin N × Fin 1)) :
    ⇑(gaugeState χ ψ) =ᵐ[torusMeasure (Fin N × Fin 1)]
      fun y => exp (((∑ r, χ (proj r y)) : ℝ) * I) * ψ y :=
  (phase_memLp χ ψ).coeFn_toLp

theorem gaugeState_norm (χ : C(UnitAddTorus (Fin 1), ℝ)) (ψ : TorusL2 (Fin N × Fin 1)) :
    ‖gaugeState χ ψ‖ = ‖ψ‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [gaugeState_ae χ ψ] with y hy
  rw [hy, norm_mul, norm_exp_ofReal_mul_I, one_mul]

theorem gaugeState_add (χ η : C(UnitAddTorus (Fin 1), ℝ)) (ψ : TorusL2 (Fin N × Fin 1)) :
    gaugeState χ (gaugeState η ψ) = gaugeState (χ+η) ψ := by
  apply Lp.ext
  filter_upwards [gaugeState_ae χ (gaugeState η ψ), gaugeState_ae η ψ, gaugeState_ae (χ+η) ψ]
    with y h g h'
  rw [h, g, h', ← mul_assoc, ← exp_add]
  simp [Finset.sum_add_distrib, add_mul]

theorem gaugeState_zero (ψ : TorusL2 (Fin N × Fin 1)) : gaugeState 0 ψ = ψ := by
  apply Lp.ext
  filter_upwards [gaugeState_ae 0 ψ] with y h
  simpa using h

theorem gaugeState_inverse (χ : C(UnitAddTorus (Fin 1), ℝ)) (ψ : TorusL2 (Fin N × Fin 1)) :
    gaugeState (-χ) (gaugeState χ ψ) = ψ := by rw [gaugeState_add, neg_add_cancel, gaugeState_zero]

/-- Equality of the complete one-body density in position space. -/
theorem gaugeState_density [NeZero N] (χ : C(UnitAddTorus (Fin 1), ℝ)) (ψ : TorusL2 (Fin N × Fin 1)) :
    densityFn (gaugeState χ ψ) =ᵐ[torusMeasure (Fin 1)] densityFn ψ := by
  have e := densityFn_congr_ae (gaugeState_ae χ ψ)
  filter_upwards [e] with x hx
  simpa only [densityFn, norm_mul, norm_exp_ofReal_mul_I, one_mul] using hx

/-- A spatial gauge transformation acts identically on all particle labels and
preserves both bosonic and fermionic exchange symmetry. -/
theorem gaugeState_exchange (χ : C(UnitAddTorus (Fin 1), ℝ)) (ψ : TorusL2 (Fin N × Fin 1))
    {fermionic : Bool} (hψ : IsSymm fermionic (toWf ψ)) :
    IsSymm fermionic (toWf (gaugeState χ ψ)) := by
  let φ := gaugeState χ ψ
  have old := (isSymm_iff fermionic (toWf ψ) (memL2N_toWf ψ)).mp hψ
  rw [wfToL2_toWf] at old
  apply (isSymm_iff fermionic (toWf φ) (memL2N_toWf φ)).mpr
  rw [wfToL2_toWf]
  intro σ
  let h := measurePreserving_comp_equiv (particlePerm (D := 1) σ)
  let ε : ℂ := if fermionic then ((Equiv.Perm.sign σ : ℤ) : ℂ) else 1
  have perm := Lp.coeFn_compMeasurePreserving ψ h
  rw [old σ] at perm
  have sym := (Lp.coeFn_smul ε ψ).symm.trans perm
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving φ h, h.quasiMeasurePreserving.ae
    (gaugeState_ae χ ψ), gaugeState_ae χ ψ, sym, Lp.coeFn_smul ε φ] with y hl hp hg hs hr
  change _ = ε • φ y at hr
  rw [hr, hl]
  change φ (y ∘ particlePerm σ) = ε * φ y
  change φ (y ∘ particlePerm σ) = _ at hp
  change ε * ψ y = ψ (y ∘ particlePerm σ) at hs
  rw [hp, ← hs, show φ y = _ from hg, mul_left_comm]
  have e : (∑ r, χ (proj r (y ∘ particlePerm σ))) = ∑ r, χ (proj r y) :=
    Equiv.sum_comp σ (fun r => χ (proj r y))
  rw [e]

end QM.ManyBody.Torus.Ring
