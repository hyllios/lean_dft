/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.BoseCubic.Source

/-!
# Uniform inverse fields for periodic cubic Bose gases

## Main results

* `uniform_inverse` determines the gap and linear source at fixed depletion.
* `recover` recovers the original fields at finite volume.
* `inverse_limit` determines the limiting fields, including gap closure.
-/

namespace DFT.Lattice.Bridge.BoseCloud.Cubic

open QM.ManyBody.BoseMode Filter Topology Set Real
noncomputable section

/-- In a uniform reference the source acts on the bottom mode.
The pair consists of the gap and the intensive linear source. -/
def Represents (β : ℝ) (n : ℕ) (d : ℝ) (z : ℂ) (p : ℝ × ℂ) :=
  0 < p.1 ∧ density β n p.1 = d ∧ p.2 / (p.1 : ℂ) = z

variable {β ρ d h : ℝ} (hb : 0 < β)

/-- Use the zero-source number equation at the prescribed incoherent density. -/
def inverse (hb : 0 < β) (n : ℕ) (d : ℝ) (z : ℂ) : ℝ × ℂ :=
  let e := gap (box hb n).toProfile d 0
  (e, (e : ℂ) * z)

/-- The unshifted hopping has minimum energy -6. -/
def onsite (p : ℝ × ℂ) := 6 + p.1

theorem uniform_inverse (n : ℕ) (hd : 0 < d) (z : ℂ) (p : ℝ × ℂ) :
    Represents β n d z p ↔ p = inverse hb n d z := by
  obtain ⟨hp, he⟩ := finite_equation (box hb n) hd le_rfl
  simp only [total, zero_div, zero_pow (by decide : 2 ≠ 0), zero_add] at he
  constructor
  · rintro ⟨hg, hd', hz⟩
    have hu := (box hb n).strict.injOn (mem_Ioi.mpr hg) (mem_Ioi.mpr hp) (hd'.trans he.symm)
    apply Prod.ext hu
    change p.2 = _ * z
    rw [← hu, ← hz]
    exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hg.ne')).symm
  · rintro rfl
    refine ⟨hp, he, ?_⟩
    exact mul_div_cancel_left₀ z (Complex.ofReal_ne_zero.mpr hp.ne')

theorem recover (n : ℕ) (hr : 0 < ρ) (hh : 0 ≤ h) :
    inverse hb n (incoherent (box hb n).toProfile ρ h) (amplitude (box hb n).toProfile ρ h) =
      (gap (box hb n).toProfile ρ h, (h : ℂ)) := by
  have hp := (finite_equation (box hb n) hr hh).1
  have hd : 0 < incoherent (box hb n).toProfile ρ h :=
    lt_of_lt_of_le (div_pos (inv_pos.mpr (depletion_den_pos hb hp)) (by positivity))
      (lowest hb n hp)
  symm
  apply (uniform_inverse hb n hd _ _).mp
  exact ⟨hp, rfl, (Complex.ofReal_div _ _).symm⟩

theorem inverse_limit (hd : 0 < d) (z : ℂ) :
    Tendsto (fun n ↦ inverse hb n d z) atTop (𝓝 (edge β d, (edge β d : ℂ) * z)) ∧
    Tendsto (fun n ↦ onsite (inverse hb n d z)) atTop (𝓝 (6 + edge β d)) ∧
    (0 < edge β d ↔ d < cloud β 0) := by
  have ht := zero_gap_limit hb hd
  refine ⟨ht.prodMk_nhds ((Complex.continuous_ofReal.continuousAt.tendsto.comp ht).mul_const z),
    tendsto_const_nhds.add ht, ?_⟩
  refine ⟨fun hp ↦ lt_of_not_ge fun hl ↦ ?_, fun hl ↦ (edge_spec hb hd hl).1⟩
  exact hp.ne (edge_zero hl).symm

end
end DFT.Lattice.Bridge.BoseCloud.Cubic
