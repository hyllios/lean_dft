/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Collective.Saturation

/-!
# Prescribing any positive finite longitudinal slope

A source on the inverse square-root scale selects the
same order for every fixed positive prefactor. The
prefactor fixes the susceptibility.

## Main results

* `prescribed` gives the source, limiting order and limiting slope.
-/

namespace DFT.Lattice.Bridge.Collective

noncomputable section
open Real Filter Topology

variable {L : ℕ} {β h : ℝ}

def tune (β s : ℝ) (L : ℕ) := (√(2*β*s))⁻¹ / √(L : ℝ)

theorem prescribed (hb : 0 < β) {s : ℝ} (hs : 0 < s) :
    Tendsto (tune β s) atTop (𝓝 0) ∧
    Tendsto (fun L => order L β (tune β s L)) atTop (𝓝 (1/2)) ∧
    Tendsto (fun L => deriv (order L β) (tune β s L)) atTop (𝓝 s) := by
  have hr := Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hz : Tendsto (tune β s) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hr
  have hp : ∀ᶠ L in atTop, 0 < tune β s L := by
    filter_upwards [eventually_gt_atTop 0] with L hl
    unfold tune
    positivity
  have ht : Tendsto (fun L : ℕ => L*tune β s L) atTop atTop := by
    refine (hr.const_mul_atTop (by positivity : 0 < (√(2*β*s))⁻¹)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hl
    simp only [Function.comp_apply,tune]
    field_simp
    rw [sq_sqrt (Nat.cast_nonneg _)]
  obtain ⟨ho,hd⟩ := selection hb hp hz ht
  refine ⟨hz,ho,?_⟩
  have hw := hd.const_mul s
  rw [mul_one] at hw
  refine hw.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hl
  have he : s*(2*β*L*(tune β s L)^2) = 1 := by
    rw [tune,div_pow,inv_pow,sq_sqrt (by positivity),sq_sqrt (Nat.cast_nonneg _)]
    field_simp
  rw [← mul_assoc,he,one_mul]

end

end DFT.Lattice.Bridge.Collective
