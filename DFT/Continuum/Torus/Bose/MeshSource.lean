/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Bose.Mesh
import DFT.Continuum.Torus.Bose.Source

/-!
# Uniform bounds on the source in continuum units

## Main results

* `mesh_field_bounds` bounds all three real fields in periodic H⁻¹
  for a fixed strictly positive depletion and complex H¹ amplitude.
-/

noncomputable section

namespace DFT.Continuum.Torus.Bose

open MeasureTheory Set ForMathlib SturmLiouville DFT.Continuum.Line.GroundState
open DFT.Continuum.Torus.GroundState DFT.Lattice.Bridge.BoseLattice QM.ManyBody.Torus.Ring

variable {M : ℕ} [NeZero M] {β : ℝ}

open Matrix.Spectral

/-- Site amplitudes in the lattice normalization. -/
def meshAmplitude (M : ℕ) (φ : Amplitude) (i : Fin M) :=
  amplitude φ (QM.ManyBody.Torus.Ring.site i) / (Real.sqrt M : ℂ)

/-- Field pair fitting the samples of the given profiles. -/
def MeshFit (β : ℝ) (d : periodicSpace) (φ : Amplitude)
    (p : (Fin M → ℝ) × (Fin M → ℂ)) :=
  Thermal (kinetic M) β (sampled (sample M d) (meshAmplitude M φ)) (meshAmplitude M φ) p

/-- Action of the fitted one-particle matrix on real continuum values. -/
def action (v : Fin M → ℝ) (f : periodicSpace) (i : Fin M) :=
  (M : ℝ) ^ 2 * (sample M f i - sample M f (i + 1)) +
  (M : ℝ) ^ 2 * (sample M f i - sample M f (i - 1)) + v i * sample M f i

variable {p : (Fin M → ℝ) × (Fin M → ℂ)} {φ : Amplitude} {d : periodicSpace}

lemma mesh_source (hb : 0 < β) (fit : MeshFit β d φ p) (i : Fin M) :
    (Real.sqrt M : ℂ) * p.2 i = (action p.1 φ.1 i : ℂ) + (action p.1 φ.2 i : ℂ) * Complex.I := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have hn : (Real.sqrt M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hm).ne'
  rw [((thermal_iff hb).mp fit).2, grid_action]
  unfold action meshAmplitude amplitude sample
  push_cast
  field_simp
  ring

lemma weak_action (v : Fin M → ℝ) (f g : periodicSpace) :
    atomic (action v f) g =
      (M : ℝ) * (∑ i, (sample M f (i + 1) - sample M f i) *
        (sample M g (i + 1) - sample M g i)) + atomic v (periodicProduct f g) := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have hs (i : Fin M) : sample M (periodicProduct f g) i =
      sample M f i * sample M g i := fnE_dE2 _ _ (site_mem i)
  let a := sample M f
  let b := sample M g
  have shift : ∑ i, (M : ℝ) ^ 2 * (a i - a (i - 1)) * b i =
      ∑ i, (M : ℝ) ^ 2 * (a (i + 1) - a i) * b (i + 1) := by
    simpa using (Equiv.sum_comp (Equiv.addRight (1 : Fin M))
      (fun i ↦ (M : ℝ) ^ 2 * (a i - a (i - 1)) * b i)).symm
  rw [atomic_apply, atomic_apply, pairing, pairing, div_eq_iff hm.ne',
    add_mul, div_mul_cancel₀ _ hm.ne']
  simp only [hs, action, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [shift, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by unfold a b; ring


lemma atomic_action_bound {B : ℝ} (hB : 0 < B) (v : Fin M → ℝ)
    (hv : ‖atomic v‖ ≤ B) (f : periodicSpace) :
    ‖atomic (action v f)‖ ≤ ‖f‖ + B * ((1 + 2 * ‖evE‖) * ‖f‖) := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro g hg
  rw [weak_action]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · let a (i : Fin M) := sample M f (i + 1) - sample M f i
    let b (i : Fin M) := sample M g (i + 1) - sample M g i
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [Real.norm_eq_abs, sq_abs]
    calc
      _ ≤ variation (sample M f) * variation (sample M g) := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
        rw [mul_pow]
        refine (mul_le_mul_of_nonneg_left h (sq_nonneg (M : ℝ))).trans_eq ?_
        unfold a b variation
        ring
      _ ≤ ‖f‖ ^ 2 * ‖g‖ ^ 2 :=
        mul_le_mul (sample_variation M f) (sample_variation M g)
          (by unfold variation; positivity) (sq_nonneg _)
      _ = _ := by rw [hg, one_pow, mul_one]
  · have h : ‖periodicProduct f g‖ ≤ (1 + 2 * ‖evE‖) * ‖f‖ * ‖g‖ :=
      norm_dE2_le f.val g.val
    rw [hg, mul_one] at h
    exact ((atomic v).le_opNorm _).trans (mul_le_mul hv h (norm_nonneg _) hB.le)

/-- Both components are in continuum units, with the same cell weight as the potential. -/
def sourceRe (η : Fin M → ℂ) := atomic (fun i ↦ Real.sqrt M * (η i).re)

def sourceIm (η : Fin M → ℂ) := atomic (fun i ↦ Real.sqrt M * (η i).im)

theorem mesh_field_bounds (hb : 0 < β) (d : periodicSpace)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, 0 < fnE d.val t) (φ : Amplitude) :
    ∃ B > 0, ∀ (M : ℕ) [NeZero M] (p : (Fin M → ℝ) × (Fin M → ℂ)), MeshFit β d φ p →
      ‖atomic p.1‖ ≤ B ∧ ‖sourceRe p.2‖ ≤ B ∧ ‖sourceIm p.2‖ ≤ B := by
  obtain ⟨C, hC, bound⟩ := mesh_potential_bound hb d hd
  let b (f : periodicSpace) := ‖f‖ + C * ((1 + 2 * ‖evE‖) * ‖f‖)
  refine ⟨max C (max (b φ.1) (b φ.2)), hC.trans_le (le_max_left ..), ?_⟩
  intro M _ p fit
  have hv := bound M _ p fit
  have h₁ : sourceRe p.2 = atomic (action p.1 φ.1) := by
    apply congrArg atomic
    funext i
    simpa using congrArg Complex.re (mesh_source hb fit i)
  have h₂ : sourceIm p.2 = atomic (action p.1 φ.2) := by
    apply congrArg atomic
    funext i
    simpa using congrArg Complex.im (mesh_source hb fit i)
  rw [h₁, h₂]
  exact ⟨hv.trans (le_max_left ..),
    (atomic_action_bound hC p.1 hv φ.1).trans ((le_max_left ..).trans (le_max_right ..)),
    (atomic_action_bound hC p.1 hv φ.2).trans ((le_max_right ..).trans (le_max_right ..))⟩

end DFT.Continuum.Torus.Bose
