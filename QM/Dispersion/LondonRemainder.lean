/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.MolecularUpperBound

/-!
# Seventh-order remainder for the hydrogen variational upper bound

## Main results

* `singlet_energy_remainder` gives the absolute remainder in the normalized
  energy of the symmetric trial.
* `hydrogen_ground_energy_upper_remainder` transfers the one-sided estimate
  to the molecular ground energy including nuclear repulsion.
-/

namespace QM.Dispersion

open MeasureTheory Set Real Filter HydrogenPair QM.Schrodinger.HVZ
open scoped Topology
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "X" => (E × E)

private lemma scaled_product_energy {n : E} (hn : ‖n‖ = 1) :
    Tendsto (fun R : ℝ => R^7 * ∫ p, hydrogenProductEnergyDensity (R • n) p) atTop (𝓝 0) := by
  have H := (tendsto_hydrogenCutoffMass.const_mul 2).mul (tendsto_pow_mul_hydrogen_cutoff_form 7)
  rw [mul_zero] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hz : ‖R • n‖ = R := by simp [norm_smul, hn, abs_of_pos hR]
  have he := (hydrogenProduct_energy (R • n) (norm_ne_zero_iff.mp (hz.trans_ne hR.ne'))).2
  change (∫ p, hydrogenProductEnergyDensity (R • n) p) = _ at he
  rw [he,hz]; ring

/-- For each fixed unit axis the absolute error of the shifted singlet Rayleigh
quotient about its certified leading term is eventually at most C/R⁷. -/
theorem singlet_energy_remainder {n : E} (hn : ‖n‖ = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop,
      |(∫ p, singletMolecularForm R n p) / (∫ p, (singletOrbital R n p)^2) +
        (6313807/971504 : ℝ)/R^6| ≤ C/R^7 := by
  let q := (6313807/971504 : ℝ)
  let N (R : ℝ) := ∫ p, correlatedMolecularForm R n p
  let M (R : ℝ) := ∫ p : X, (correlatedOrbital R n p.1 p.2)^2
  let U (R : ℝ) := ∫ p, hydrogenProductEnergyDensity (R • n) p
  let D (R : ℝ) := dipoleRadialEnergy (localizedRadialTrial R)
  let V (R : ℝ) := ∫ p, correlatedPotentialDensity R n p
  have hm (R : ℝ) : M R = ∫ p, correlatedTrialDensity R n p ∂volume.prod volume := by
    unfold M; simp_rw [correlatedOrbital_sq]; rfl
  obtain ⟨A,hA,hv⟩ := correlated_interatomic_energy hn
  obtain ⟨B,hB,hb⟩ := correlated_mass_error_bound hn
  have hq : 0 ≤ q := by norm_num [q]
  refine ⟨2*(2+A+q*B), by positivity, ?_⟩
  have hu := (scaled_product_energy hn).abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1))
  have hd := tendsto_scaled_radial_energy_error.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1))
  have hmass := (tendsto_correlated_trial_mass hn).eventually (lt_mem_nhds (by norm_num : (1/2:ℝ) < 1))
  filter_upwards [eventually_ge_atTop (1:ℝ),hu,hd,hb,hmass] with R hR hU hD hB' hM
  rw [← hm] at hB' hM
  have hr : 0 < R := by linarith
  have hmpos : 0 < M R := by linarith
  change |R^7*U R| < 1 at hU
  change |R*(D R-q)| < 1 at hD
  have hV : |R^7*(V R+2*q/R^6)| ≤ A := by
    rw [abs_mul,abs_of_pos (pow_pos hr 7),mul_comm]
    exact (le_div_iff₀ (pow_pos hr 7)).mp (hv R hR).2
  have hN : N R = U R + (1/R^6)*D R + V R := (correlated_molecular_energy hR hn).2
  have hnorm : |q*(R*(M R-1))| ≤ q*B := by
    rw [abs_mul,abs_of_nonneg hq,abs_mul,abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left hB' hq
  have e : R^7 * (N R / M R + q/R^6) =
      (R^7*U R + R*(D R-q) + R^7*(V R + 2*q/R^6) + q*(R*(M R-1))) / M R := by
    rw [hN]; field_simp [hr.ne',hmpos.ne']; ring
  obtain ⟨mass,energy⟩ := singlet_trial_integrals hR hn
  change (∫ p, (singletOrbital R n p)^2) = 2*M R at mass
  change (∫ p, singletMolecularForm R n p) = 2*N R at energy
  rw [mass, energy, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  change |N R / M R + q/R^6| ≤ _
  apply (le_div_iff₀ (pow_pos hr 7)).2
  rw [mul_comm, ← abs_of_pos (pow_pos hr 7), ← abs_mul, e, abs_div, abs_of_pos hmpos]
  apply (div_le_iff₀ hmpos).2
  calc _ ≤ |R^7*U R| + |R*(D R-q)| + |R^7*(V R+2*q/R^6)| + |q*(R*(M R-1))| := by
             grw [abs_add_le, abs_add_le, abs_add_le]
       _ ≤ 2 + A + q*B := by
             simpa only [one_add_one_eq_two] using add_le_add (add_le_add (add_le_add hU.le hD.le) hV) hnorm
       _ ≤ _ := by
             have hh := mul_le_mul_of_nonneg_left hM.le (show 0 ≤ 2*(2+A+q*B) by positivity)
             convert hh using 1; ring

/-- The neutral hydrogen ground energy, shifted by one Hartree and including
nuclear repulsion, admits the certified upper estimate −q/R⁶ + C/R⁷. -/
theorem hydrogen_ground_energy_upper_remainder {n : E} (hn : ‖n‖ = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop,
      molEnergy 2 ![0,R • n] (fun _ => 1) + 1/R + 1 ≤
        -(6313807/971504 : ℝ)/R^6 + C/R^7 := by
  obtain ⟨C,hC,h⟩ := singlet_energy_remainder hn
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop (0 : ℝ),
    (tendsto_singlet_mass hn).eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 2))] with R hrem hR hm
  have hle := (le_div_iff₀ hm).2 (hydrogen_ground_energy_le_singlet hR n)
  have he := (le_abs_self _).trans hrem
  rw [neg_div, add_comm (-(6313807/971504/R^6 : ℝ)), ← sub_eq_add_neg]
  exact hle.trans (le_sub_iff_add_le.mpr he)

end QM.Dispersion
