/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.GroundState.HarrimanOrbitals
import QM.ManyBody.Torus.Ring.OrbitalProducts

/-!
# Harriman orbitals in the circle Fourier form domain

## Main results

* `harriman_family` packages the normalized orbitals and their weak derivatives in circle
  L², with bounds uniform over the occupied frequencies.
-/

noncomputable section

namespace DFT.Continuum.Torus.GroundState

open MeasureTheory Set AddCircle Complex SturmLiouville DFT.Continuum.Line.GroundState
open QM.ManyBody.Torus.Ring

def familyBound (N : ℕ) : ℝ := 2 + 16 * ∑ i : Fin N, phaseSpeed (i : ℕ) ^ 2

lemma familyBound_nonneg (N : ℕ) : 0 ≤ familyBound N := by unfold familyBound; positivity

theorem harriman_family (N : ℕ) {g : ℝ → ℝ} (hg : H1N g) (hc : Continuous g) (ht : g 1 = g 0)
    (hm : ∫ t, g t ^ 2 ∂vol01 = 1) :
    ∃ f d : Fin N → CircleL2, Orthonormal ℂ f ∧
      (∀ i, ⇑(f i) =ᵐ[haarAddCircle] liftIoc 1 0 (harrimanOrbital g (i : ℕ))) ∧
      (∀ i k, fourierCoeff (d i) k = 2 * Real.pi * I * k * fourierCoeff (f i) k) ∧
      ∀ i, ‖d i‖ ^ 2 ≤ familyBound N * (1 + kinM g) := by
  let a (i : Fin N) := harrimanOrbital g (i : ℕ)
  have reg (i : Fin N) : PeriodicH1 (a i) := (harriman_regular hg hc ht hm _).1
  let A (i : Fin N) : C(UnitAddCircle, ℂ) := ⟨liftIoc 1 0 (a i),
    liftIoc_zero_continuous (reg i).trace_eq.symm (by simpa only [uIcc_of_le zero_le_one]
      using (reg i).ac.continuousOn)⟩
  let f (i : Fin N) : CircleL2 := ContinuousMap.toLp 2 haarAddCircle ℂ (A i)
  have hfa (i : Fin N) : ⇑(f i) =ᵐ[haarAddCircle] liftIoc 1 0 (a i) :=
    ContinuousMap.coeFn_toLp haarAddCircle (A i)
  have hdm (i : Fin N) : MemLp (liftIoc 1 0 (deriv (a i))) 2 haarAddCircle :=
    lift_mem ((memLp_two_iff_integrable_sq_norm (measurable_deriv _).aestronglyMeasurable).2
      (kinetic_integrable (reg i)))
  let d (i : Fin N) : CircleL2 := (hdm i).toLp _
  have hda (i : Fin N) : ⇑(d i) =ᵐ[haarAddCircle] liftIoc 1 0 (deriv (a i)) := (hdm i).coeFn_toLp
  refine ⟨f, d, orthonormal_iff_ite.mpr (fun i j => ?_), hfa, fun i k => ?_, fun i => ?_⟩
  · rw [L2.inner_def]
    calc
      _ = ∫ x, inner ℂ (liftIoc 1 0 (a i) x) (liftIoc 1 0 (a j) x) ∂haarAddCircle := by
        apply integral_congr_ae; filter_upwards [hfa i, hfa j] with x hi hj; rw [hi, hj]
      _ = ∫ t, inner ℂ (a i t) (a j t) ∂vol01 := by
        rw [integral_period_cover]
        apply integral_congr_ae; filter_upwards [lifted_ae (a i), lifted_ae (a j)] with t hi hj
        rw [hi, hj]
      _ = _ := by simpa [a, Fin.val_inj] using harriman_inner hc hm (i : ℕ) (j : ℕ)
  · rw [fourierCoeff_congr_ae (hda i), fourierCoeff_congr_ae (hfa i)]
    exact orbital_fourier_derivative (reg i) k
  · have hn : ‖d i‖ ^ 2 = ∫ t, ‖deriv (a i) t‖ ^ 2 ∂vol01 := by
      rw [← circle_norm_sq, integral_congr_ae ((hda i).mono fun _ e =>
        congrArg (fun z : ℂ => ‖z‖ ^ 2) e), integral_period_cover]
      exact integral_congr_ae ((lifted_ae (deriv (a i))).mono fun _ e =>
        congrArg (fun z : ℂ => ‖z‖ ^ 2) e)
    rw [hn]
    apply (harriman_regular hg hc ht hm (i : ℕ)).2.trans
    have := Finset.single_le_sum (f := fun i : Fin N => phaseSpeed (i : ℕ) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    unfold familyBound
    have hK : 0 ≤ kinM g := integral_nonneg fun _ => sq_nonneg _
    gcongr

end DFT.Continuum.Torus.GroundState
