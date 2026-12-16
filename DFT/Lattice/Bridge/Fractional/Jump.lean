/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Fractional.Parity
import DFT.Lattice.Bridge.Ensemble.Gaps

/-!
# One-particle and pair thresholds

Compare the one-sided slopes of the lower hull at half filling.
With attraction, the neutral singlet gap equals the difference
of pair thresholds per particle.

## Main results

* `jump` computes the slope difference at every resolution up to one.
* `comparison` relates the attractive case to the two other gaps.
-/

namespace DFT.Lattice.Bridge.Fractional

noncomputable section
open Real KohnSham HubbardDimer

variable {t U θ ν : ℝ}

def chargeGap (t U : ℝ) :=
  if U < 0 then U - E0 t U else cH t U - 2 * t

def hull (t U : ℝ) (ν : ℝ) := numberEnsembleEnergy (table t U) ν

lemma odd (ht : 0 < t) (hu : U < 0) :
    table t U 1 - hull t U 1 = saving t U ∧
    table t U 3 - hull t U 3 = saving t U := by
  unfold hull saving
  rw [interpolation ht hu (by norm_num : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 4),
    interpolation ht hu (by norm_num : (3 : ℝ) ∈ Set.Icc (0 : ℝ) 4)]
  norm_num [table,max_def]
  ring

lemma nearby (ht : 0 < t) (U : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    hull t U (2 - θ) = E0 t U - θ * ((U - chargeGap t U) / 2) ∧
    hull t U (2 + θ) = E0 t U + θ * ((U + chargeGap t U) / 2) := by
  have h0 := hθ.1
  have h1 := hθ.2
  unfold hull chargeGap
  split_ifs with hu
  · rw [interpolation ht hu (show 2 - θ ∈ Set.Icc (0 : ℝ) 4 from
        ⟨by linarith,by linarith⟩),
      interpolation ht hu (show 2 + θ ∈ Set.Icc (0 : ℝ) 4 from
        ⟨by linarith,by linarith⟩),max_eq_right (by linarith : 2 - θ - 2 ≤ 0),
      max_eq_left (by linarith : 0 ≤ 2 + θ - 2)]
    constructor <;> ring
  have hl := repulsive ht (le_of_not_gt hu) 1
    (show 1 - θ ∈ Set.Icc (0 : ℝ) 1 from ⟨by linarith,by linarith⟩)
  have hr := repulsive ht (le_of_not_gt hu) 2 hθ
  norm_num [Fin.succ] at hl hr
  rw [show 1 + (1 - θ) = 2 - θ by ring] at hl
  rw [hl,hr]
  norm_num [table,E0]
  constructor <;> ring

theorem jump (ht : 0 < t) (U : ℝ) (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) :
    (hull t U (2 + θ) - hull t U 2) / θ -
      (hull t U 2 - hull t U (2 - θ)) / θ = chargeGap t U := by
  have he : hull t U 2 = E0 t U := by
    simpa using (nearby ht U (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by simp)).1
  obtain ⟨hl,hr⟩ := nearby ht U ⟨hθ.1.le,hθ.2⟩
  rw [he,hl,hr]
  have h0 := hθ.1
  field_simp
  ring

theorem comparison (ht : 0 < t) (hu : U < 0) :
    chargeGap t U = (U + cH t U) / 2 ∧
    chargeGap t U = Ensemble.Dimer.symE t U 1 - Ensemble.Dimer.symE t U 0 ∧
    chargeGap t U < 2 * t ∧
    cH t U - 2 * t - chargeGap t U = 2 * saving t U ∧ 0 < saving t U := by
  rw [chargeGap,ite_eq_left hu]
  refine ⟨by unfold E0; ring,rfl,(attraction ht hu).2.2,?_,(attraction ht hu).1⟩
  unfold saving E0
  ring

end

end DFT.Lattice.Bridge.Fractional
