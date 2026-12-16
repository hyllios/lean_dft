/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.MeshLift
import DFT.Continuum.Torus.Bose.MeshCompact

/-!
# Convergent grid energies yield continuum eigenfunctions

## Main results

* `mode_compact` extracts a normalized continuum eigenfunction from real
  grid modes whose energies have a finite limit.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose

open MeasureTheory Set ForMathlib SturmLiouville DFT.Continuum.Line.GroundState
open DFT.Continuum.Torus.GroundState DFT.Lattice.Bridge.BoseLattice QM.ManyBody.Torus.Ring

variable {M : ℕ} [NeZero M] {β : ℝ}

open Filter Topology Matrix Matrix.Spectral

lemma lift_mode {z v : Fin M → ℝ} {e : ℝ}
    (h : field (kinetic M) v *ᵥ (fun i ↦ (z i : ℂ)) = (e : ℂ) • (fun i ↦ (z i : ℂ)))
    (g : periodicSpace) :
    orbitalForm (atomic v) (meshLift z) g =
      e * atomic (fun _ : Fin M ↦ 1) (periodicProduct (meshLift z) g) := by
  have act (i : Fin M) : action v (meshLift z) i = e * z i := by
    have H := congrFun h i
    rw [grid_action, Pi.smul_apply, smul_eq_mul] at H
    rw [action, sample_meshLift]
    exact_mod_cast H
  have hs (i : Fin M) : sample M (periodicProduct (meshLift z) g) i = z i * sample M g i := by
    change fnE (dE2 _ _) _ = _
    rw [fnE_dE2 _ _ (site_mem i)]
    exact congrArg (· * sample M g i) (congrFun (sample_meshLift z) i)
  rw [lift_form, atomic_apply, atomic_apply]
  simp only [pairing, act, hs, one_mul, ← mul_div_assoc, Finset.mul_sum, mul_assoc]

theorem mode_compact {m : ℕ → ℕ} [∀ j, NeZero (m j)] {z v : ∀ j, Fin (m j) → ℝ}
    {e : ℕ → ℝ} {E : ℝ} {V : RingDual} (hm : Tendsto m atTop atTop)
    (hv : Tendsto (fun j ↦ atomic (v j)) atTop (𝓝 V)) (he : Tendsto e atTop (𝓝 E))
    (h : ∀ j, field (kinetic (m j)) (v j) *ᵥ (fun i ↦ (z j i : ℂ)) =
      (e j : ℂ) • (fun i ↦ (z j i : ℂ)))
    (hn : ∀ j, (∑ i, z j i ^ 2) / m j = 1) :
    ∃ (f : periodicSpace) (k : ℕ → ℕ), StrictMono k ∧
      Tendsto (fun j ↦ meshLift (z (k j))) atTop (𝓝 f) ∧ ‖JE f.val‖ ^ 2 = 1 ∧
      ∀ g : periodicSpace, orbitalForm V f g = E * inner ℝ (JE f.val) (JE g.val) := by
  let q (j) := atomic (fun _ : Fin (m j) ↦ 1)
  have hq : Tendsto q atTop (𝓝 ringIntegral) := quadrature_limit hm
  let u (j) := meshLift (z j)
  have eq (j g) : orbitalForm (atomic (v j) - e j • q j) (u j) g = 0 := by
    have H := lift_mode (h j) g
    simp only [orbitalForm_apply, sub_apply, smul_apply, smul_eq_mul, q, u] at H ⊢
    linarith
  have mass (j) : q j (periodicProduct (u j) (u j)) = 1 := by
    have H (i : Fin (m j)) : sample (m j) (periodicProduct (u j) (u j)) i = z j i ^ 2 := by
      have hh := fnE_dE2 (u j).val (u j).val (site_mem i)
      change _ = sample (m j) (u j) i * sample (m j) (u j) i at hh
      rw [show sample (m j) (u j) = z j from sample_meshLift _, ← sq] at hh
      exact hh
    simpa only [q, atomic_apply, pairing, one_mul, H] using (hn j)
  obtain ⟨f, k, hk, hf, h1, H⟩ := kernel_compact (hv.sub (he.smul hq)) hq eq mass
  refine ⟨f, k, hk, hf, h1, fun g ↦ ?_⟩
  have H' := H g
  rw [orbitalForm_apply, sub_apply, smul_apply, smul_eq_mul, integral_periodicProduct] at H'
  rw [orbitalForm_apply]
  linarith

end DFT.Continuum.Torus.Bose
