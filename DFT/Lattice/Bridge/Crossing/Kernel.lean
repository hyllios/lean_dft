/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Crossing.Response

/-!
# A rank-one matrix kernel pole at the avoided crossing

The odd channel drops out of the inverse difference. In the even
channel a conserved strength cancels the affine term in squared
frequency. The residue is a positive multiple of a rank-one projector.

## Main results

* `kernel_formula` derives the pole and constant from matrix inversion.
* `kernel_residue` verifies the punctured limit and the rank of the residue.
-/

namespace DFT.Lattice.Bridge.Crossing

noncomputable section
open Real Matrix Ensemble Filter Topology

def kernel (g x z : ℝ) : Channel := (free z)⁻¹ - (response g x z)⁻¹

variable {g x z : ℝ}

private lemma regular_part (g x z : ℝ) :
    (z-4)*(z-pole g x) - (z-(lines g x).A)*(z-(lines g x).B) =
      8 * (constant g x * (z-pole g x) + residue g x) := by
  linear_combination (z-pole g x) * sum_eq g x + residue_eq g x

theorem kernel_formula (hg : 0 < g) (hx : radius g x < 2 + x)
    (h₁ : z ≠ 1) (h₄ : z ≠ 4)
    (ha : z ≠ (lines g x).A) (hb : z ≠ (lines g x).B) (hd : z ≠ pole g x) :
    kernel g x z = evenOnly (constant g x + residue g x / (z-pole g x)) := by
  have hn : 2 / (z-1) ≠ (0 : ℝ) := div_ne_zero (by norm_num) (sub_ne_zero.mpr h₁)
  have hf : 8 / (z-4) ≠ (0 : ℝ) := div_ne_zero (by norm_num) (sub_ne_zero.mpr h₄)
  have hi : (lines g x).response z ≠ 0 := by
    intro he
    apply hd
    rw [← zero_formula hg]
    exact ((lines g x).unique_zero (active hg hx)).2.2 z ha hb he
  have he : (8 / (z-4))⁻¹ - ((lines g x).response z)⁻¹ =
      constant g x + residue g x / (z-pole g x) := by
    rw [TwoLines.factor _ (active hg hx) ha hb, strength_sum hg, zero_formula hg,
      inv_div, inv_div]
    field_simp [sub_ne_zero.mpr hd]
    linarith only [regular_part g x z]
  rw [kernel, reference, interacting hg, inverse hn hf, inverse hn hi]
  rw [inv_div] at he
  ext i j
  fin_cases i <;> fin_cases j <;> simp [evenOnly, channels, he]

private lemma avoid (d c : ℝ) : ∀ᶠ z in 𝓝[≠] d, z ≠ c := by
  by_cases h : d = c
  · subst c
    exact self_mem_nhdsWithin
  · exact mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h)

theorem kernel_residue (hg : 0 < g) (hx : radius g x < 2 + x) :
    Tendsto (fun z => (z - pole g x) • kernel g x z)
      (𝓝[≠] (pole g x)) (𝓝 (evenOnly (residue g x))) ∧
    0 < residue g x ∧ (evenOnly (residue g x)).rank = 1 := by
  have hp := (residue_formula hg hx).2
  refine ⟨?_,hp,rank_one hp.ne'⟩
  have hc : ContinuousAt (fun z => (z-pole g x) • evenOnly (constant g x) +
      evenOnly (residue g x)) (pole g x) := by fun_prop
  have hl := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {pole g x}ᶜ))
  simp only [sub_self, zero_smul, zero_add] at hl
  apply hl.congr'
  filter_upwards [avoid (pole g x) 1, avoid (pole g x) 4,
    avoid (pole g x) (lines g x).A, avoid (pole g x) (lines g x).B,
    avoid (pole g x) (pole g x)] with z h₁ h₄ ha hb hd
  rw [kernel_formula hg hx h₁ h₄ ha hb hd]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [evenOnly, channels]
  field_simp [sub_ne_zero.mpr hd]

end

end DFT.Lattice.Bridge.Crossing
