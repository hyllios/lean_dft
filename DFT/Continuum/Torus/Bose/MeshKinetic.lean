/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.MeshResponse

/-!
# Convergence of the discrete kinetic term in the dual norm

## Main results

* `kinetic_limit` gives convergence uniformly on the unit ball of periodic H¹.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose

open MeasureTheory Set ForMathlib SturmLiouville DFT.Continuum.Line.GroundState
open DFT.Continuum.Torus.GroundState DFT.Lattice.Bridge.BoseLattice QM.ManyBody.Torus.Ring

variable {M : ℕ} [NeZero M] {β : ℝ}

open Filter Topology

/-- Atomic negative second derivative of the sampled profile. -/
def meshKinetic (M : ℕ) [NeZero M] (f : periodicSpace) : RingDual :=
  atomic (action (0 : Fin M → ℝ) f)

lemma meshKinetic_apply (f g : periodicSpace) :
    meshKinetic M f g = (M : ℝ) * (∑ i, (sample M f (i + 1) - sample M f i) *
      (sample M g (i + 1) - sample M g i)) := by
  rw [meshKinetic, weak_action, atomic_apply]
  simp [pairing]

lemma split_action (v : Fin M → ℝ) (f g : periodicSpace) :
    atomic (action v f) g = meshKinetic M f g + atomic v (periodicProduct f g) := by
  rw [weak_action, meshKinetic_apply]

private lemma variation_affine (M : ℕ) [NeZero M] (f g : periodicSpace) (t : ℝ) :
    variation (sample M (f + t • g)) = variation (sample M f) + 2 * t * meshKinetic M f g +
      t ^ 2 * variation (sample M g) := by
  have h (i : Fin M) : sample M (f + t • g) i =
      sample M f i + t * sample M g i := fnE_add_smul _ _ _ (site_mem i)
  simp only [variation, meshKinetic_apply, h, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma defect_bound (M : ℕ) [NeZero M] (f g : periodicSpace) (hg : ‖g‖ = 1) :
    ((meshKinetic M f - orbitalForm 0 f) g) ^ 2 ≤
      ‖f.val.snd‖ ^ 2 - variation (sample M f) := by
  let t := meshKinetic M f g - inner ℝ f.val.snd g.val.snd
  have h := sample_variation_gradient M (f + t • g)
  rw [variation_affine, show (f + t • g).val.snd = f.val.snd + t • g.val.snd from rfl,
    norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h
  have hv : 0 ≤ variation (sample M g) := by unfold variation; positivity
  have hn : ‖g.val.snd‖ ≤ 1 := (Line.GroundState.norm_snd_le g.val).trans_eq hg
  have H := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hn (n := 2)) (sq_nonneg t)
  have L := mul_nonneg (sq_nonneg t) hv
  simp only [sub_apply, orbitalForm_apply, zero_apply,
    add_zero]
  dsimp only [t] at h H L
  linarith only [h, H, L]

theorem kinetic_limit {m : ℕ → ℕ} [∀ j, NeZero (m j)] (hm : Tendsto m atTop atTop)
    (f : periodicSpace) :
    Tendsto (fun j ↦ meshKinetic (m j) f) atTop (𝓝 (orbitalForm 0 f)) := by
  have ht := (tendsto_const_nhds (x := ‖f.val.snd‖ ^ 2)).sub (gradient_limit hm f)
  rw [sub_self] at ht
  refine (tendsto_iff_norm_sub_tendsto_zero (E := RingDual)).mpr ?_
  have h := ht.sqrt
  rw [Real.sqrt_zero] at h
  refine squeeze_zero (fun j ↦ norm_nonneg (meshKinetic (m j) f - orbitalForm 0 f)) (fun j ↦ ?_) h
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (Real.sqrt_nonneg _)
  intro g hg
  rw [Real.norm_eq_abs]
  exact Real.abs_le_sqrt (defect_bound (m j) f g hg)

end DFT.Continuum.Torus.Bose
