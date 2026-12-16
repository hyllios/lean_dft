/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Coupling.Decrease

/-!
# Comparing the pair and response integrals on the dimer

The left-site charge variance is D minus x². Hence the integrated
response difference measures exactly the change in pair number.
This argument keeps the frequency integral inside the coupling integral.

## Main results

* `frequency` evaluates the full frequency integral.
* `correlation` gives the correlation energy by fluctuation and dissipation.
-/

namespace DFT.Lattice.Bridge.Coupling

noncomputable section
open Matrix Real Filter Topology HubbardDimer DimerLimit
open DFT.Lattice.HK DFT.Lattice.KohnSham DFT.Lattice.Spin DFT.Lattice.TDDFT QM.Finite

variable {t U x r s z v : ℝ}
open MeasureTheory

def response (t U x ω : ℝ) :=
  densityResponse (operator t U x) (wave t U x) occD ω 0 0

def area (t U x : ℝ) := ∫ ω in Set.Ioi (0 : ℝ), response t U x ω

def areaDiff (t U x : ℝ) :=
  ∫ ω in Set.Ioi (0 : ℝ), response t U x ω - response t 0 x ω

theorem frequency (ht : 0 < t) (hu : 0 ≤ U) (hx : |x| < 1) :
    IntegrableOn (response t U x) (Set.Ioi 0) ∧ area t U x = -π * (pair t U x - x ^ 2) := by
  obtain ⟨hg,hn,_,hs⟩ := fixed ht hu hx
  have hh := pairOccupation_sub_eq_integral (symmetric t U _) occD hg hn hs 0 0
  rw [variance ht hu hx] at hh
  exact hh

lemma sub_area (ht : 0 < t) (hu : 0 ≤ U) (hx : |x| < 1) :
    areaDiff t U x = -π * (pair t U x - pair t 0 x) := by
  obtain ⟨ha,hb⟩ := frequency ht hu hx
  obtain ⟨hc,hd⟩ := frequency ht le_rfl hx
  rw [areaDiff,integral_sub ha hc]
  change area t U x - area t 0 x = _
  rw [hb,hd]
  ring

lemma integrable (ht : 0 < t) (hu : 0 ≤ U) (hx : |x| < 1) :
    IntervalIntegrable (fun s => pair t (s * U) x) volume 0 1 := by
  apply AntitoneOn.intervalIntegrable
  rw [Set.uIcc_of_le zero_le_one]
  intro a ha b hb h
  exact pair_mono ht hx (mul_nonneg ha.1 hu) (mul_nonneg hb.1 hu)
    (mul_le_mul_of_nonneg_right h hu)

theorem correlation (ht : 0 < t) (hu : 0 ≤ U) (hx : |x| < 1) :
    search t U x - search t 0 x - U * ((1 + x ^ 2) / 2) =
      -U / π * ∫ s in (0 : ℝ)..1, areaDiff t (s * U) x := by
  have hh : (∫ s in (0 : ℝ)..1, areaDiff t (s * U) x) =
      ∫ s in (0 : ℝ)..1, -π * (pair t (s * U) x - pair t 0 x) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    exact sub_area ht (mul_nonneg hs.1 hu) hx
  rw [hh,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (integrable ht hu hx) intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul,← adiabatic ht hu hx,
    intervalIntegral.integral_const_mul,free_pair ht hx]
  have hp := Real.pi_pos
  field_simp
  ring

end

end DFT.Lattice.Bridge.Coupling
