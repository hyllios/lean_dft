/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.SpinBreaking.FieldRay

/-!
# Site charges, staggered spin and the zero-field triplet

The ionic amplitudes stay equal for every field. The moment
comes from interference of the neutral singlet and triplet.

## Main results

* `field_data` evaluates all three observables for any ground vector.
* `triplet_energy` computes the energy of the entire triplet sector.
* `singlet_zero` shows that the exact zero-field state remains a singlet.
-/

namespace DFT.Lattice.Bridge.SpinBreaking

noncomputable section
open Real Matrix HubbardDimer
open scoped ComplexConjugate

variable {t U h : ℝ} {s : Sector}

lemma ray_moment (t U h : ℝ) (z : ℂ) :
    (fieldRay t U h z).moment = 4*tripletRatio t U h*‖z‖^2 := by
  simp only [fieldRay,Sector.moment,Complex.sq_norm,Complex.normSq_apply]
  simp [Complex.mul_re,Complex.mul_im]
  ring

theorem field_data (ht : 0 < t) (hu : 0 < U) (hs : s.unit)
    (he : s.biased t U h = -binding t U h) :
    s.left = 1 ∧ s.right = 1 ∧ s.moment = staggered t U h := by
  obtain ⟨z,rfl⟩ := (ground_iff ht hu hs).mp he
  have hn := hs
  rw [Sector.unit,ray_mass] at hn
  have hi : (fieldRay t U h z).ionic = 2*‖(fieldRay t U h z).b‖^2 := by
    simp only [fieldRay,Sector.ionic]
    ring
  unfold Sector.unit at hs
  rw [Sector.left,Sector.right,ray_moment,staggered,eq_div_iff (mix_positive t U h).ne']
  exact ⟨by linarith,by linarith,by linear_combination 2*tripletRatio t U h*hn⟩

theorem triplet_energy (hs : s.unit) (ht : s.spin = 2) (t U : ℝ) :
    s.energy t U = 0 := by
  have hi : 0 ≤ s.ionic := by unfold Sector.ionic; positivity
  unfold Sector.unit at hs
  have hc : ‖s.c+s.d‖^2 = 0 := by linarith [s.spin_split,sq_nonneg ‖s.c+s.d‖]
  have hz : s.ionic = 0 := by linarith [s.spin_split]
  have he : s.c+s.d = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hc)
  simp [Sector.energy_formula,hz,Sector.bond,he]

theorem singlet_zero (ht : 0 < t) (hu : 0 < U) (hs : s.unit)
    (he : s.biased t U 0 = -binding t U 0) :
    s.spin = 0 ∧ s.energy t U = -J t U := by
  have hh : s.energy t U = -J t U := by simpa [Sector.biased,binding_zero ht hu] using he
  refine ⟨?_,hh⟩
  obtain ⟨z,rfl⟩ := (ground_iff ht hu hs).mp he
  simp [fieldRay,Sector.spin,tripletRatio]

end

end DFT.Lattice.Bridge.SpinBreaking
