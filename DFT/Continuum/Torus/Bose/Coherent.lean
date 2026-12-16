/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.Compactness
import DFT.Continuum.Torus.GroundState.SpinlessSlater

/-!
# Positivity of the scalar coherent energy

## Main results

* `orbital_pos` transfers positivity from the thermal spectrum to the real
  periodic one-body form by a normalized, fully polarized trial state.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose

open Set Real Filter Topology ForMathlib SturmLiouville DFT.Continuum.Line.GroundState
open DFT.Continuum.Torus.GroundState Thermal QM.ManyBody.BoseMode

variable {v w : RingDual} {s : RingSpectrum free v} {u : RingSpectrum free w} {β : ℝ}

open QM.ManyBody.Torus.Ring MeasureTheory UnitAddTorus

private lemma polarized_trial (z : SpinlessState 0) :
    ∃ x : UnitFermion 0, stateKinetic x + v (stateDensity x) ≤ z.energy v := by
  let K := spinorKinetic (fun _ : Unit ↦ z.wave) (fun _ ↦ z.regular)
  have hk (j : Fin 1) : ∃ f, HasWeakDeriv j z.wave f ∧ ‖f‖ ^ 2 ≤ K := by
    refine ⟨_, (hasWeakDerivMulti_single _ _ _).mp
      ((z.regular (Pi.single j 1) (by simp [Fin.eq_zero j])).choose_spec), ?_⟩
    rw [Fin.eq_zero j]
    simp [K, spinorKinetic]
  obtain ⟨hp, ht⟩ := polarized_form z.wave hk 1
  let x : UnitFermion 0 := by
    refine ⟨⟨polarized z.wave, hp, fun a σ ↦ ?_⟩, ?_⟩
    · have hσ : σ = 1 := Equiv.ext fun i ↦ (Fin.eq_zero (σ i)).trans (Fin.eq_zero i).symm
      rw [hσ]
      apply Lp.ext
      filter_upwards [Lp.coeFn_compMeasurePreserving (polarized z.wave a)
        (perm_preserving (1 : Equiv.Perm (Fin 1)))] with y h
      exact h.trans (by simp)
    · rw [Finset.sum_eq_single 0]
      · simp [polarized, polarizedWithSpin, z.norm_one]
      · intro a _ ha
        simp [polarized, polarizedWithSpin, ha]
      · simp
  have hd : stateDensity x = z.density := by
    apply Subtype.ext
    apply JE_injective
    apply Lp.ext
    refine (JE_ae _).trans ((totalDensityRep_ae _ _).trans ?_)
    refine EventuallyEq.trans ?_ (((totalDensityRep_ae _ _).symm).trans (JE_ae _).symm)
    apply ae_of_all
    intro t
    change totalDensity (polarized z.wave) _ = _
    simp only [totalDensity, Fintype.sum_prod_type, Fintype.sum_unique]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single 0]
    · simp [polarized, polarizedWithSpin]
    · intro a _ ha
      simp [polarized, polarizedWithSpin, ha, coordMarginal]
    · simp
  refine ⟨x, ?_⟩
  rw [hd]
  apply add_le_add_left
  change spinorKinetic (polarized z.wave) hp ≤ K
  simpa using ht

theorem orbital_pos (he : ∀ i, 0 < s.E i) {f : periodicSpace} (hf : f ≠ 0) :
    0 < orbitalForm v f f := by
  have hn : 0 < ‖JE f.val‖ := norm_pos_iff.mpr fun h ↦ hf
    (Subtype.ext (JE_injective (h.trans (map_zero JE).symm)))
  let g := ‖JE f.val‖⁻¹ • f
  have ho : Orthonormal ℝ (fun _ : Fin 1 ↦ JE g.val) := by
    refine ⟨fun _ ↦ ?_, fun i j h ↦ (h (Subsingleton.elim i j)).elim⟩
    change ‖JE (‖JE f.val‖⁻¹ • f.val)‖ = 1
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  obtain ⟨z, _, energy⟩ := exists_spinless_slater (n := 0) (fun _ ↦ g) ho
  obtain ⟨x, hx⟩ := polarized_trial (v := v) z
  have pos := (trial_pos he x).trans_le hx
  rw [energy] at pos
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, zero_add, one_smul,
    g, map_smul, smul_apply, smul_eq_mul] at pos
  exact pos_of_mul_pos_right (pos_of_mul_pos_right pos (inv_pos.mpr hn).le) (inv_pos.mpr hn).le

end DFT.Continuum.Torus.Bose
