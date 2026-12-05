/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.GroundState.EnergyForms
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Limits of periodic distributional potential energies

## Main results

* `exists_subseq_density_potential_limit` identifies the weak H¹ limit of densities
  under strong L² convergence and a uniform kinetic bound.
-/

noncomputable section

namespace DFT.Continuum.Torus.GroundState

open Set Filter Topology MeasureTheory ForMathlib UnitAddTorus SturmLiouville
open InnerProductSpace DFT.Continuum.Line.GroundState QM.ManyBody.Torus.Ring

theorem exists_subseq_density_potential_limit {n : ℕ}
    (y : ℕ → TorusL2 (Fin (n + 1))) (u : TorusL2 (Fin (n + 1)))
    (hy : ∀ k, MemWs 1 (y k)) (hu : MemWs 1 u) (hlim : Tendsto y atTop (𝓝 u))
    {K : ℝ} (hK : ∀ k, spinorKinetic (fun _ : Unit => y k) (fun _ => hy k) ≤ K) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ v : RingDual,
      Tendsto (fun k => v (totalDensityRep (fun _ : Unit => y (φ k)) (fun _ => hy _)))
        atTop (𝓝 (v (totalDensityRep (fun _ : Unit => u) (fun _ => hu)))) := by
  let : CompleteSpace periodicSpace :=
    ((deltaH ⟨1, by simp⟩ - deltaH ⟨0, by simp⟩).isClosed_ker).isComplete.completeSpace_coe
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  let ρ k := totalDensityRep (fun _ : Unit => y k) (fun _ => hy k)
  let d := totalDensityRep (fun _ : Unit => u) (fun _ => hu)
  obtain ⟨M, hM⟩ := hlim.norm.bddAbove_range
  have bounded (v : RingDual) : ∃ C, ∀ k, |v (ρ k)| ≤ C := by
    obtain ⟨C, hC, bound⟩ := many_particle_form_bound v (ε := 1) one_pos
    refine ⟨K + C * ((n + 1 : ℕ) * M ^ 2), fun k => ?_⟩
    have H := bound n Unit (fun _ => y k) (fun _ => hy k)
    simp only [one_mul, Fintype.sum_unique] at H
    exact H.trans (add_le_add (hK k) (by gcongr; exact hM (mem_range_self k)))
  let R := toDual ℝ periodicSpace
  obtain ⟨B, hB⟩ := banach_steinhaus (g := fun k => R (ρ k)) (fun t => by
    obtain ⟨C, hC⟩ := bounded (R t)
    refine ⟨C, fun k => ?_⟩
    change ‖inner ℝ (ρ k) t‖ ≤ C
    rw [real_inner_comm, Real.norm_eq_abs]
    exact hC k)
  let a k : WeakDual ℝ periodicSpace := StrongDual.toWeakDual (R (ρ k))
  have mem k : a k ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : RingDual) B := by
    change dist (R (ρ k)) 0 ≤ B
    exact (dist_zero_right (R (ρ k))).le.trans (hB k)
  obtain ⟨w, _, φ, hφ, hconv⟩ := WeakDual.isSeqCompact_closedBall ℝ periodicSpace 0 B mem
  let z := R.symm w.toStrongDual
  have weak (v : RingDual) : Tendsto (fun k => v (ρ (φ k))) atTop (𝓝 (v z)) := by
    have H := ((WeakDual.eval_continuous (R.symm v)).tendsto w).comp hconv
    change Tendsto (fun k => inner ℝ (ρ (φ k)) (R.symm v)) atTop
      (𝓝 (w.toStrongDual (R.symm v))) at H
    have swap (t : periodicSpace) : inner ℝ t (R.symm v) = v t :=
      (real_inner_comm _ _).trans toDual_symm_apply
    have wz : w.toStrongDual (R.symm v) = v z :=
      (toDual_symm_apply (𝕜 := ℝ) (x := R.symm v) (y := w.toStrongDual)).symm.trans (swap z)
    simpa only [swap, wz] using H
  let L : periodicSpace →L[ℝ] CircleL1 := ⟨densityEmbedding, densityEmbedding_continuous⟩
  have strong : Tendsto (fun k => L (ρ k)) atTop (𝓝 (L d)) := by
    have one : Tendsto (fun k (_ : Unit) => y k) atTop (𝓝 (fun _ : Unit => u)) :=
      tendsto_pi_nhds.mpr fun _ => hlim
    change Tendsto (fun k => densityEmbedding (totalDensityRep _ _)) _
      (𝓝 (densityEmbedding (totalDensityRep _ _)))
    simp only [densityEmbedding_total]
    have H := (densityPairing (n := n) (S := Unit)).continuous₂.tendsto
      ((fun _ : Unit => u), (fun _ : Unit => u))
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using H.comp (one.prodMk_nhds one)
  have he : z = d := by
    apply densityEmbedding_injective
    apply sub_eq_zero.mp
    apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
    intro l
    have H := tendsto_nhds_unique (weak (l.comp L))
      ((l.continuous.continuousAt.tendsto.comp strong).comp hφ.tendsto_atTop)
    exact (map_sub l _ _).trans (sub_eq_zero.mpr H)
  refine ⟨φ, hφ, fun v => ?_⟩
  change Tendsto _ _ (𝓝 (v d))
  rw [← he]
  exact weak v

end DFT.Continuum.Torus.GroundState
