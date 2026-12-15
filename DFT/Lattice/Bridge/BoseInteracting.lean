/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.Bose.Fluctuations
import DFT.Lattice.Bridge.BoseMode

/-!
# Ideal thermal representation of an interacting condensate

## Main results

* `represents_iff` determines the fields matching both Griffin variables.
* `small_fields` bounds those fields on removing the physical source after
  taking large volumes.
-/

namespace DFT.Lattice.Bridge.BoseMode.Interacting
open QM.ManyBody.Bose.Repulsive QM.Finite Filter Topology
noncomputable section

def particles (k : ℕ) (β μ h : ℝ) := (k : ℝ) ^ 2 * density k β μ h

def condensate (k : ℕ) (β μ h : ℝ) := (k : ℂ) * expect (ρ k β μ h) (A k)

def auxiliaryGap (k : ℕ) (β μ h : ℝ) := gap β (depletion k β μ h)

def source (k : ℕ) (β μ h : ℝ) := auxiliaryGap k β μ h * amplitude k β μ h

variable {k : ℕ} {β μ h ε j : ℝ}

lemma difference (k : ℕ) (β μ : ℝ) (hh : 0 < h) :
    particles k β μ h - ‖condensate k β μ h‖ ^ 2 = depletion k β μ h := by
  rw [condensate, real_amplitude k β μ hh, norm_mul, Complex.norm_real, Complex.norm_natCast,
    Real.norm_eq_abs, mul_pow, sq_abs]
  unfold particles depletion
  ring

theorem represents_iff (hk : 0 < k) (hb : 0 < β) (μ : ℝ) (hh : 0 < h) :
    Thermal β ε ((k : ℂ) * j) (particles k β μ h) (condensate k β μ h) ↔
      ε = auxiliaryGap k β μ h ∧ j = source k β μ h := by
  rw [thermal_inverse hb, difference k β μ hh, and_iff_right (depletion_pos hk β μ h),
    condensate, real_amplitude k β μ hh, mul_left_comm (ε : ℂ), ← Complex.ofReal_mul,
    mul_right_inj' (show (k : ℂ) ≠ 0 by exact_mod_cast hk.ne'), Complex.ofReal_inj]
  exact and_congr_right fun he => by rw [he]; rfl

private lemma bound (hk : 0 < k) (hb : 0 < β) (hh : 0 < h)
    (hu : 2 * β * h ≤ amplitude k β μ h) :
    0 < auxiliaryGap k β μ h ∧ 0 ≤ source k β μ h ∧ source k β μ h ≤ 4 * h := by
  have hd := depletion_pos hk β μ h
  have hg := gap_pos hb hd
  refine ⟨hg, mul_nonneg hg.le ((by positivity : 0 ≤ 2 * β * h).trans hu), ?_⟩
  have he : amplitude k β μ h ≤ 4 * h * (β * depletion k β μ h) := by
    linarith [fluctuation hk hb μ hh]
  have hl : auxiliaryGap k β μ h ≤ (β * depletion k β μ h)⁻¹ := by
    unfold auxiliaryGap gap
    rw [div_le_iff₀ hb, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hb.ne', mul_one]
    linarith [Real.log_le_sub_one_of_pos
      (show 0 < 1 + (depletion k β μ h)⁻¹ by positivity)]
  unfold source
  refine (mul_le_mul_of_nonneg_right hl ((by positivity : 0 ≤ 2 * β * h).trans hu)).trans ?_
  rw [← div_eq_inv_mul, div_le_iff₀ (by positivity)]
  exact he

theorem small_fields (hb : 0 < β) (hp : 0 < μ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ k : ℕ in atTop,
      (0 < auxiliaryGap k β μ h ∧ auxiliaryGap k β μ h ≤ 8 * h / radius μ) ∧
      (0 ≤ source k β μ h ∧ source k β μ h ≤ 4 * h) := by
  have hr := radius_pos hp
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0 : ℝ) < radius μ / (4 * β) by positivity))] with h hh hu
  have hh' : 0 < h := hh
  have he := ((bulk hb hp hh').1).eventually
    (lt_mem_nhds (show radius μ / 2 < branch μ h by linarith [(branch_spec hp hh').1]))
  filter_upwards [he, eventually_gt_atTop 0] with k hk hk'
  have hu' := (lt_div_iff₀ (by positivity : 0 < 4 * β)).mp hu
  obtain ⟨hg, hs, hs'⟩ := bound hk' hb hh' (μ := μ) (by linarith)
  refine ⟨⟨hg, (le_div_iff₀ hr).mpr ?_⟩, hs, hs'⟩
  unfold source at hs'
  nlinarith

end
end DFT.Lattice.Bridge.BoseMode.Interacting
