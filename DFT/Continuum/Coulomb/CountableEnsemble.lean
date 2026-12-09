/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Coulomb.FiniteEnsemble

/-!
# Finite approximation of countable molecular ensembles

## Main results

For a probability distribution on molecular trials the mean density converges
in L¹. If the mean internal energy is finite, assigning the remaining weight
of each partial sum to the first trial gives finite ensembles converging in
both density and mean energy.
-/

noncomputable section

open MeasureTheory QM.Schrodinger.Kato QM.Schrodinger.HVZ Filter Topology

namespace DFT.Continuum.Coulomb

variable {N : ℕ}

/-- A normalized molecular trial has one-body density of L¹ norm N. -/
theorem MolecularFormTrial.norm_densityL1 (u : MolecularFormTrial N) :
    ‖u.densityL1‖ = (N : ℝ) := by
  rw [L1.norm_eq_integral_norm]
  calc
    _ = ∫ r, u.density r := by
      apply integral_congr_ae
      filter_upwards [u.coe_densityL1] with r hr
      rw [hr, Real.norm_of_nonneg]
      unfold MolecularFormTrial.density oneDensity
      exact Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    _ = N * ‖u.state.val‖ ^ 2 := by
      rw [norm_sq_eq_integral]
      exact integral_oneDensity (Lp.memLp u.state.val).norm.integrable_sq
    _ = _ := by rw [show ‖u.state.val‖ = 1 from u.normalized]; ring

/-- The sum of the L¹ norms of the weighted trial densities is the electron number. -/
theorem hasSum_norm_weighted_density (u : ℕ → MolecularFormTrial N) {w : ℕ → ℝ}
    (hw : ∀ i, 0 ≤ w i) (h1 : HasSum w 1) :
    HasSum (fun i => ‖w i • (u i).densityL1‖) (N : ℝ) := by
  simpa only [norm_smul, Real.norm_of_nonneg (hw _), MolecularFormTrial.norm_densityL1,
    one_mul] using h1.mul_right (N : ℝ)

/-- Keep the first m terms and put the residual probability on the first trial. -/
def truncatedEnsemblePair (u : ℕ → MolecularFormTrial N) (w : ℕ → ℝ) (m : ℕ) :
    (R3 →₁[volume] ℝ) × ℝ :=
  (1 - ∑ i ∈ Finset.range m, w i) • ((u 0).densityL1, (u 0).internalEnergy) +
    ∑ i ∈ Finset.range m, w i • ((u i).densityL1, (u i).internalEnergy)

/-- Every truncation is an attainable pair with total probability one, including m = 0. -/
theorem truncatedEnsemblePair_mem (u : ℕ → MolecularFormTrial N) {w : ℕ → ℝ}
    (hw : ∀ i, 0 ≤ w i) (h1 : HasSum w 1) (m : ℕ) :
    truncatedEnsemblePair u w m ∈ finiteMixturePairs N := by
  rw [finiteMixturePairs_eq_convexHull]
  let rem := 1 - ∑ i ∈ Finset.range m, w i
  let weights : Option (Fin m) → ℝ := Option.elim' rem (fun i => w i.val)
  let trial : Option (Fin m) → MolecularFormTrial N := Option.elim' (u 0) (fun i => u i.val)
  apply mem_convexHull_of_exists_fintype weights (fun j => ((trial j).densityL1,
    (trial j).internalEnergy))
  · intro j
    cases j with
    | none => exact sub_nonneg.mpr (sum_le_hasSum _ (fun i _ => hw i) h1)
    | some i => exact hw i.val
  · simp [weights, Fintype.sum_option, Fin.sum_univ_eq_sum_range, rem]
  · exact fun j => ⟨trial j, rfl⟩
  · rw [Fintype.sum_option]
    exact congrArg (rem • ((u 0).densityL1, (u 0).internalEnergy) + ·)
      (Fin.sum_univ_eq_sum_range (fun i => w i • ((u i).densityL1, (u i).internalEnergy)) m)

/-- The normalized finite truncations converge to the countable ensemble's
L¹ density and its finite mean internal energy in the product topology. -/
theorem tendsto_truncatedEnsemblePair (u : ℕ → MolecularFormTrial N) {w : ℕ → ℝ} {e : ℝ}
    (hw : ∀ i, 0 ≤ w i) (h1 : HasSum w 1)
    (he : HasSum (fun i => w i * (u i).internalEnergy) e) :
    Tendsto (truncatedEnsemblePair u w) atTop
      (𝓝 ((∑' i, w i • (u i).densityL1), e)) := by
  have hd := (hasSum_norm_weighted_density u hw h1).summable.of_norm
  have hp := (hd.hasSum.prodMk he).tendsto_sum_nat
  have hr : Tendsto (fun m => 1 - ∑ i ∈ Finset.range m, w i) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1.tendsto_sum_nat
  have h := (hr.smul (tendsto_const_nhds (x := ((u 0).densityL1, (u 0).internalEnergy)))).add hp
  rw [zero_smul, zero_add] at h
  apply h.congr
  intro m
  simp only [truncatedEnsemblePair, Prod.smul_mk, smul_eq_mul]

/-- Every finite-energy countable ensemble pair lies in the L¹ × ℝ closure
of the finite-ensemble pairs. -/
theorem countableEnsemblePair_mem_closure (u : ℕ → MolecularFormTrial N) {w : ℕ → ℝ} {e : ℝ}
    (hw : ∀ i, 0 ≤ w i) (h1 : HasSum w 1) (he : HasSum (fun i => w i * (u i).internalEnergy) e) :
    ((∑' i, w i • (u i).densityL1), e) ∈ closure (finiteMixturePairs N) :=
  mem_closure_of_tendsto (tendsto_truncatedEnsemblePair u hw h1 he)
    (Eventually.of_forall (truncatedEnsemblePair_mem u hw h1))

end DFT.Continuum.Coulomb
