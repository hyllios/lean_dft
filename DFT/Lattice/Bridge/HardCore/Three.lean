/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.HardCore.Readout
import DFT.Lattice.Bridge.BoseMode

/-!
# One-site inversion for three kinds of particles

Prescribe one occupation and one complex amplitude. In the spinful
model count half the electron charge and use the onsite pair amplitude.
In the Bose model use a stable linear source without squeezing.

## Main results

* `One.three_fits` constructs all three thermal references at the same data.
* `One.cooling` takes their gaps and sources to zero at fixed data.
-/

namespace DFT.Lattice.Bridge.HardCore
namespace One

noncomputable section
open Real Matrix QM.Finite Filter Topology

variable {m β r : ℝ} {z : ℂ}

private lemma fractions (p : Axis) (hr : 0 ≤ r) :
    (1 + (ratio r : ℂ))⁻¹ • (p.P + (ratio r : ℂ) • p.Q) =
      ((1+↑r)/2 : ℂ) • p.P + ((1-↑r)/2 : ℂ) • p.Q := by
  have hn : (1 : ℂ) + r ≠ 0 := by exact_mod_cast (by positivity : 1 + r ≠ 0)
  have he : 1 + (ratio r : ℂ) = 2/(1+(r : ℂ)) := by
    unfold ratio
    push_cast
    field_simp
    ring
  rw [he, inv_div, smul_add, smul_smul]
  congr 2
  unfold ratio
  push_cast
  field_simp

lemma gap_nonneg (hb : 0 < β) (hr : 0 ≤ r) (hl : r < 1) :
    0 ≤ gap β r ∧ (gap β r = 0 ↔ r = 0) := by
  rcases hr.eq_or_lt with he | hp
  · subst r
    simp [gap]
  have h : 0 < gap β r :=
    div_pos (log_pos ((one_lt_div (sub_pos.mpr hl)).mpr (by linarith))) hb
  simp [h.le,h.ne',hp.ne']

def boseGap (β m : ℝ) (z : ℂ) := BoseMode.gap β (m-‖z‖^2)

theorem three_fits (h : ‖z‖ ^ 2 < m * (1 - m)) :
    ∃ p : Axis, ∀ β : ℝ, 0 < β →
      gibbs (hard p (gap β (radius m z))) β = site m z ∧
      readout (gibbs (spin p (gap β (radius m z))) β) = site m z ∧
      BoseMode.Thermal β (boseGap β m z) (boseGap β m z * z) m z := by
  obtain ⟨p,hp⟩ := decomposition m z
  obtain ⟨hr,hl⟩ := interior h
  refine ⟨p,fun β hb => ?_⟩
  have he : gibbs (hard p (gap β (radius m z))) β = site m z := by
    rw [hard_gibbs, boltzmann_ratio hb hr hl, fractions p hr, hp]
  exact ⟨he,(equal_data _ _ _).trans he,(BoseMode.thermal_inverse hb).mpr
    ⟨by nlinarith [sq_nonneg m],rfl,rfl⟩⟩

theorem cooling (h : ‖z‖ ^ 2 < m * (1 - m)) (p : Axis) :
    Tendsto (fun β => gap β (radius m z)) atTop (𝓝 0) ∧
    Tendsto (fun β => hard p (gap β (radius m z))) atTop (𝓝 0) ∧
    Tendsto (fun β => spin p (gap β (radius m z))) atTop (𝓝 0) ∧
    Tendsto (fun β => boseGap β m z) atTop (𝓝 0) ∧
    Tendsto (fun β => (boseGap β m z : ℂ) * z) atTop (𝓝 0) := by
  have hg : Tendsto (fun β => gap β (radius m z)) atTop (𝓝 0) :=
    tendsto_id.const_div_atTop _
  obtain ⟨_,hf⟩ := three_fits h
  refine ⟨hg,?_,?_,BoseMode.cooling fun β hb => (hf β hb).2.2⟩
  · have hc : Continuous (hard p) := by unfold hard; fun_prop
    simpa [Function.comp_def, hard] using (hc.tendsto 0).comp hg
  · have he (G : ℝ) : spin p G = (G : ℂ) • spin p 1 := by
      rw [spin, spin, blocks_smul, hard, hard, smul_smul]
      simp [mul_comm]
    have hu := (Complex.continuous_ofReal.continuousAt.tendsto.comp hg).smul
      (tendsto_const_nhds (x := spin p 1))
    rw [Complex.ofReal_zero, zero_smul] at hu
    exact hu.congr fun β => (he (gap β (radius m z))).symm

end
end One

end DFT.Lattice.Bridge.HardCore
