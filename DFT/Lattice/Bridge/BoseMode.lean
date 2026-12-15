/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.ManyBody.BoseMode

/-!
# Griffin variables of a linearly driven ideal Bose mode

## Main results

* `thermal_inverse` characterizes all stable fields giving the prescribed
  number expectation and complex condensate amplitude at positive temperature.
* `ground_range` characterizes the stable ground-state data.
* `cooling` proves that the inverse fields vanish on cooling at fixed depletion.
-/

namespace DFT.Lattice.Bridge.BoseMode

open QM.ManyBody.BoseMode Filter Topology
noncomputable section

/-- Stable Gibbs representation of the data by a gap and a linear source. -/
def Thermal (β ε : ℝ) (η : ℂ) (n : ℝ) (φ : ℂ) : Prop :=
  0 < ε ∧
  HasSum (fun m => weight β ε m • lower (η / ε) (ket m) m) φ ∧
  HasSum (fun m => weight β ε m * (number (η / ε) (ket m) m).re) n

/-- Stable ground-level representation with the same two fields. -/
def Ground (ε : ℝ) (η : ℂ) (n : ℝ) (φ : ℂ) : Prop :=
  0 < ε ∧ lower (η / ε) (ket 0) 0 = φ ∧ (number (η / ε) (ket 0) 0).re = n

/-- Oscillator gap for inverse temperature `β` and target depletion `d`. -/
def gap (β d : ℝ) := Real.log (1 + d⁻¹) / β

variable {β ε n d : ℝ} {η φ : ℂ}

private lemma fields (he : 0 < ε) : η / ε = φ ↔ η = ε * φ := by
  rw [div_eq_iff (by exact_mod_cast he.ne' : (ε : ℂ) ≠ 0), mul_comm φ]

lemma thermal_iff (hb : 0 < β) (he : 0 < ε) :
    Thermal β ε η n φ ↔ n - ‖φ‖ ^ 2 = depletion β ε ∧ η = ε * φ := by
  obtain ⟨ha, hn⟩ := thermal_sums hb he (η / ε)
  constructor
  · rintro ⟨_, ha', hn'⟩
    have hu := ha.unique ha'
    refine ⟨?_, (fields he).mp hu⟩
    rw [← hn.unique hn', hu, add_sub_cancel_left]
  · rintro ⟨hd, hf⟩
    refine ⟨he, ?_, ?_⟩
    · rwa [← (fields he).mpr hf]
    · rwa [show n = ‖φ‖ ^ 2 + depletion β ε by linarith, ← (fields he).mpr hf]

lemma inverse_depletion (hb : 0 < β) (hd : 0 < d) :
    d = depletion β ε ↔ ε = gap β d := by
  have hh : 0 < 1 + d⁻¹ := by positivity
  rw [depletion, gap, eq_div_iff hb.ne', mul_comm ε]
  constructor
  · intro h
    rw [h, inv_inv, add_sub_cancel, Real.log_exp]
  · intro h
    rw [h, Real.exp_log hh, add_sub_cancel_left, inv_inv]

lemma gap_pos (hb : 0 < β) (hd : 0 < d) : 0 < gap β d :=
  div_pos (Real.log_pos (lt_add_of_pos_right _ (inv_pos.mpr hd))) hb

/-- The measured data determine both fields uniquely at positive temperature. -/
theorem thermal_inverse (hb : 0 < β) :
    Thermal β ε η n φ ↔ 0 < n - ‖φ‖ ^ 2 ∧ ε = gap β (n - ‖φ‖ ^ 2) ∧ η = ε * φ := by
  constructor
  · intro h
    obtain ⟨hd, hf⟩ := (thermal_iff hb h.1).mp h
    have hp : 0 < n - ‖φ‖ ^ 2 := by
      rw [hd, depletion]
      exact inv_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hb h.1)))
    exact ⟨hp, (inverse_depletion hb hp).mp hd, hf⟩
  · rintro ⟨hp, he, hf⟩
    have he' : 0 < ε := he.symm ▸ gap_pos hb hp
    exact (thermal_iff hb he').mpr ⟨(inverse_depletion hb hp).mpr he, hf⟩

theorem thermal_range (hb : 0 < β) :
    (∃ ε η, Thermal β ε η n φ) ↔ ‖φ‖ ^ 2 < n := by
  constructor
  · rintro ⟨ε, η, h⟩
    exact sub_pos.mp ((thermal_inverse hb).mp h).1
  · intro h
    exact ⟨gap β (n - ‖φ‖ ^ 2), _, (thermal_inverse hb).mpr ⟨sub_pos.mpr h, rfl, rfl⟩⟩

theorem ground_range : (∃ ε η, Ground ε η n φ) ↔ n = ‖φ‖ ^ 2 := by
  constructor
  · rintro ⟨ε, η, _, ha, hn⟩
    obtain ⟨h₁, h₂⟩ := ground_data (η / ε)
    rw [← hn, h₂, ← ha, h₁]
  · intro h
    refine ⟨1, φ, one_pos, ?_⟩
    simpa [h] using ground_data φ

/-- Exact inversion down to arbitrarily low temperatures forces both fields to zero. -/
theorem cooling {εs : ℝ → ℝ} {ηs : ℝ → ℂ}
    (h : ∀ β : ℝ, 0 < β → Thermal β (εs β) (ηs β) n φ) :
    Tendsto εs atTop (𝓝 0) ∧ Tendsto ηs atTop (𝓝 0) := by
  have he : Tendsto εs atTop (𝓝 0) := by
    refine (tendsto_id.const_div_atTop (Real.log (1 + (n - ‖φ‖ ^ 2)⁻¹))).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with β hb
    exact ((thermal_inverse hb).mp (h β hb)).2.1.symm
  refine ⟨he, ?_⟩
  have ht := (Complex.continuous_ofReal.continuousAt.tendsto.comp he).mul
    (tendsto_const_nhds (x := φ))
  rw [Complex.ofReal_zero, zero_mul] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with β hb
  exact ((thermal_inverse hb).mp (h β hb)).2.2.symm

end

end DFT.Lattice.Bridge.BoseMode
