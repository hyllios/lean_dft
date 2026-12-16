/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.SpinBreaking.Orbitals

/-!
# Global spin instability of the repulsive Hubbard dimer

The optimal bond order follows by minimizing one quadratic
on the half-line x ≤ 1. This bound is attained within the
collinear family, including above the spin instability.

## Main results

* `restricted_min` gives the closed-shell minimum.
* `determinant_min` gives the global minimum over all spinors.
* `optimal_data` determines spin and charge for every minimizer.
-/

namespace DFT.Lattice.Bridge.SpinBreaking

noncomputable section
open Real Matrix HubbardDimer
open scoped ComplexConjugate

def optimum (t U : ℝ) : ℝ := if U ≤ 2*t then 1 else 2*t/U

def curve (t U x : ℝ) := U*x^2/2 - 2*t*x

def minimum (t U : ℝ) := curve t U (optimum t U)

def distortion (x : ℝ) := √(1-x^2)

def best (t U : ℝ) := trial (optimum t U) (distortion (optimum t U))

variable {t U : ℝ} (ht : 0 < t) (hU : 0 ≤ U)

theorem minimum_formula :
    minimum t U = if U ≤ 2*t then U/2-2*t else -2*t^2/U := by
  unfold minimum curve optimum
  split_ifs with h
  · ring
  · by_cases hu : U = 0
    · simp [hu]
    field_simp
    ring

include ht in
lemma opt_range (U : ℝ) : 0 < optimum t U ∧ optimum t U ≤ 1 := by
  unfold optimum
  split_ifs with h
  · simp
  have hp : 0 < U := by linarith
  exact ⟨by positivity, (div_le_one hp).mpr (by linarith)⟩

lemma circle_eq {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) : x^2 + distortion x ^ 2 = 1 := by
  rw [distortion,sq_sqrt (by nlinarith)]
  ring

include ht hU in
lemma strict_opt {x : ℝ} (hx : x ≤ 1) (hne : x ≠ optimum t U) :
    minimum t U < curve t U x := by
  unfold minimum curve optimum at *
  split_ifs at * with h
  · have hh : x < 1 := hx.lt_of_ne hne
    rcases hU.eq_or_lt with he|hu
    · rw [← he]
      nlinarith
    nlinarith [mul_pos hu (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)),
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx)]
  · have hu : 0 < U := by linarith
    have he := mul_pos hu (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    field_simp at he ⊢
    linarith

include ht hU in
theorem restricted_min :
    restricted (trial 1 0) ∧ (trial 1 0).energy t U = U/2-2*t ∧
    ∀ s, restricted s → U/2-2*t ≤ s.energy t U := by
  refine ⟨closed_bond,by rw [trial_energy]; ring,?_⟩
  intro s hs
  obtain ⟨hd,hz⟩ := closed_singlet hs
  rw [Sector.energy_formula]
  nlinarith [mul_le_mul_of_nonneg_left (Sector.singlet_ionic hd hz) hU,
    mul_le_mul_of_nonneg_left (Sector.bond_one hs.1) ht.le]

include hU in
lemma envelope {s : Sector} (hs : s.determinant) : curve t U s.bond ≤ s.energy t U := by
  rw [curve,Sector.energy_formula]
  linarith [mul_le_mul_of_nonneg_left (Sector.bond_bound hs) hU]

include ht hU in
theorem determinant_min :
    (best t U).determinant ∧ (best t U).energy t U = minimum t U ∧
    ∀ s : Sector, s.determinant → minimum t U ≤ s.energy t U := by
  obtain ⟨hp,hu⟩ := opt_range ht U
  refine ⟨trial_det hp.le (circle_eq hp.le hu),trial_energy _ _ _ _,?_⟩
  intro s hs
  apply le_trans _ (envelope hU hs)
  by_cases he : s.bond = optimum t U
  · rw [he,minimum]
  exact (strict_opt ht hU (Sector.bond_one hs.1) he).le

include ht hU in
theorem optimal_data {s : Sector} (hs : s.determinant) (he : s.energy t U = minimum t U) :
    s.bond = optimum t U ∧ s.ionic = (optimum t U)^2/2 ∧ s.left = 1 ∧ s.right = 1 ∧
    s.spin = 1-(optimum t U)^2 := by
  have hx : s.bond = optimum t U := by
    by_contra hn
    exact (strict_opt ht hU (Sector.bond_one hs.1) hn).not_ge (he ▸ envelope hU hs)
  rw [← hx]
  have hi : s.ionic = s.bond^2/2 := by
    rcases hU.eq_or_lt with hu|hu
    · have h1 : s.bond = 1 := by rw [hx,← hu,optimum,ite_eq_left (by linarith)]
      rw [Sector.full_bond hs.1 h1,h1,one_pow]
    rw [Sector.energy_formula,minimum,curve,← hx] at he
    apply mul_left_cancel₀ hu.ne'
    linarith
  exact ⟨rfl,hi,Sector.saturation hs (hx.symm ▸ (opt_range ht U).1) (by linarith)⟩

end

end DFT.Lattice.Bridge.SpinBreaking
