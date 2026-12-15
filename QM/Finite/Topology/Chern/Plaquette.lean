/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Finite.Topology.Chern.Curvature
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Uniform small-plaquette error for a continuously differentiable band

The real part of the trace product stays positive on fine grids.
Its principal phase per area extends continuously through zero.
-/

open Filter Set Matrix
open scoped Real Topology ComplexConjugate Matrix.Norms.Elementwise

namespace QM.Finite.Chern
noncomputable section

variable {ι : Type*} [Fintype ι]

variable {P : Plane → Orb ι}
/-- Integral of curvature over a square via the unit-square parametrization. -/
def flux (P : Plane → Orb ι) (z : Plane) (h : ℝ) :=
  h ^ 2 * ∫ s : ℝ in 0..1, ∫ t : ℝ in 0..1, curvature P (z + h • (s, t))

/-- The area-normalized phase, extended at zero spacing. -/
def phaseDensity (P : Plane → Orb ι) (z : Plane) (h : ℝ) :=
  dslope Real.arctan 0 ((loop P z h).im / (loop P z h).re) *
    (weight P z h / (loop P z h).re)

private theorem atan (x : ℝ) : dslope Real.arctan 0 x * x = Real.arctan x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [dslope_of_ne _ hx, slope_def_field, sub_zero, div_mul_cancel₀ _ hx]
    simp

theorem Band.phase (hp : Band P) {z : Plane} {h : ℝ} (he : 0 < (loop P z h).re) :
    (loop P z h).arg = h ^ 2 * phaseDensity P z h := by
  obtain ⟨hl, hr⟩ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl he))
  calc
    _ = Real.arctan ((loop P z h).im / (loop P z h).re) := by
      rw [← Complex.tan_arg, Real.arctan_tan hl hr]
    _ = _ := by
      rw [← atan, phaseDensity, hp.loop_im]
      ring

theorem Band.phase_zero (hp : Band P) (z : Plane) :
    phaseDensity P z 0 = curvature P z := by
  simp [phaseDensity, hp.loop_zero, hp.weight_zero, Real.deriv_arctan]

private theorem atan_limit {α : Type*} [TopologicalSpace α] {a : α} {f : α → ℂ}
    {g : α → ℝ} (hf : ContinuousAt f a) (hg : ContinuousAt g a) (he : f a = 1) :
    ContinuousAt (fun p => dslope Real.arctan 0 ((f p).im / (f p).re) * (g p / (f p).re)) a := by
  have hr : ContinuousAt (fun p => (f p).re) a := Complex.continuous_re.continuousAt.comp hf
  have hi : ContinuousAt (fun p => (f p).im) a := Complex.continuous_im.continuousAt.comp hf
  have hn : (f a).re ≠ 0 := by simp [he]
  have ha : ContinuousAt (dslope Real.arctan 0) ((f a).im / (f a).re) := by
    simpa [he] using continuousAt_dslope_same.mpr (Real.differentiableAt_arctan 0)
  have hc : ContinuousAt (fun p => dslope Real.arctan 0 ((f p).im / (f p).re)) a :=
    ha.comp (f := fun p => (f p).im / (f p).re) (hi.div hr hn)
  exact hc.mul (hg.div hr hn)

theorem Band.phase_cont (hp : Band P) (z : Plane) :
    ContinuousAt (fun p : Plane × ℝ => phaseDensity P p.1 p.2) (z, 0) :=
  atan_limit (a := (z, 0)) hp.loop_cont.continuousAt hp.weight_cont.continuousAt (hp.loop_zero z)

/-- Error per unit area with its removable singularity filled in. -/
def error (P : Plane → Orb ι) (z : Plane) (h : ℝ) := phaseDensity P z h -
  ∫ s : ℝ in 0..1, ∫ t : ℝ in 0..1, curvature P (z + h • (s, t))

theorem Band.error_cont (hp : Band P) (z : Plane) :
    ContinuousAt (fun p : Plane × ℝ => error P p.1 p.2) (z, 0) := by
  have hc := hp.curvature_cont
  have hi : Continuous (fun p : Plane × ℝ =>
      ∫ s : ℝ in 0..1, ∫ t : ℝ in 0..1, curvature P (p.1 + p.2 • (s, t))) := by fun_prop
  exact (hp.phase_cont z).sub hi.continuousAt

theorem Band.error_zero (hp : Band P) (z : Plane) : error P z 0 = 0 := by
  simp [error, hp.phase_zero]

/-- Closed fundamental square. -/
def cell : Set Plane := Icc 0 1 ×ˢ Icc 0 1

/-- Uniform little-o of plaquette area. Simultaneously keeps the
triangle product in the right half-plane, away from the log cut. -/
theorem Band.plaquette (hp : Band P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝 0, ∀ z ∈ cell, 0 < (loop P z h).re ∧
      |(loop P z h).arg - flux P z h| ≤ ε * h ^ 2 := by
  let S := {p : Plane × ℝ | 0 < (loop P p.1 p.2).re ∧ |error P p.1 p.2| < ε}
  have he : cell ×ˢ ({0} : Set ℝ) ⊆ interior S := by
    rintro ⟨z, h⟩ ⟨_, hh⟩
    change h = 0 at hh
    subst h
    have hr : ContinuousAt (fun p : Plane × ℝ => (loop P p.1 p.2).re) (z, 0) :=
      (Complex.continuous_re.comp hp.loop_cont).continuousAt
    apply mem_interior_iff_mem_nhds.mpr
    exact Filter.Eventually.and (hr.eventually (lt_mem_nhds
      (show 0 < (loop P z 0).re by simp [hp.loop_zero])))
      ((hp.error_cont z).abs.eventually (gt_mem_nhds
        (show |error P z 0| < ε by simp [hp.error_zero, hε])))
  obtain ⟨u, v, _, hv, hu, hv', hs⟩ := generalized_tube_lemma
    (show IsCompact cell from isCompact_Icc.prod isCompact_Icc) isCompact_singleton
      isOpen_interior he
  filter_upwards [hv.mem_nhds (hv' (mem_singleton _))] with h hh
  intro z hz
  obtain ⟨hr, he'⟩ := interior_subset (hs (show (z, h) ∈ u ×ˢ v from ⟨hu hz, hh⟩))
  refine ⟨hr, ?_⟩
  rw [hp.phase hr, flux, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg h), mul_comm ε]
  exact mul_le_mul_of_nonneg_left he'.le (sq_nonneg h)

end
end QM.Finite.Chern
