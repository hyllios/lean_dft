/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Magnetization.Squares

/-!
# The three rays competing for the ground energy

Keep arbitrary complex coefficients, including the relative
phases of the two states at a crossing.

## Main results

* `loss_zero` characterizes the equality subspace.
* `family_mass` evaluates its weight at zero magnetization.
-/

namespace DFT.Lattice.Bridge.Magnetization

noncomputable section
open Real SpinBreaking
open scoped ComplexConjugate

variable {t U h g : ℝ} {s : Sector}

def family (t U h : ℝ) (z p q : ℂ) : Sector :=
  {fieldRay t U h z with p := p, q := q}

lemma family_mass (t U h : ℝ) (z p q : ℂ) :
    middle (family t U h z p q) = 2 * mixing t U h * ‖z‖ ^ 2 := by
  rw [← ray_mass, middle, Sector.neutral]
  simp [family,fieldRay,Sector.ionic,add_assoc]

lemma family_unit (t U h : ℝ) (z p q : ℂ) :
    (family t U h z p q).unit ↔
    2 * mixing t U h * ‖z‖ ^ 2 + ‖p‖ ^ 2 + ‖q‖ ^ 2 = 1 := by
  rw [← family_mass t U h z p q]
  simp [Sector.unit,middle,Sector.neutral,family,add_assoc]

lemma vanish {v : ℂ} (h : ‖v‖ ^ 2 = 0) : v = 0 :=
  norm_eq_zero.mp (sq_eq_zero_iff.mp h)

theorem loss_zero (ht : 0 < t) (hu : 0 < U) :
    loss s t U h = 0 ↔ ∃ z, s = family t U h z s.p s.q := by
  constructor
  · intro he
    have hp := binding_pos ht hu h
    unfold loss Sector.ionError at he
    rw [add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
      mul_eq_zero, or_iff_right (add_pos hu hp).ne',
      add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
      mul_eq_zero, or_iff_right hp.ne',div_eq_zero_iff,or_iff_left (by norm_num : (2 : ℝ) ≠ 0)]
      at he
    obtain ⟨⟨ha,hb⟩,hc⟩ := he
    have hd := sub_eq_zero.mp (vanish hc)
    refine ⟨(s.c + s.d)/2,?_⟩
    rw [show s = ⟨s.a,s.b,s.c,s.d,s.p,s.q⟩ from rfl, family, fieldRay]
    simp only [Sector.mk.injEq]
    exact ⟨by rw [sub_eq_zero.mp (vanish ha)]; ring,by rw [sub_eq_zero.mp (vanish hb)]; ring,
      by linear_combination hd/2,by linear_combination -hd/2,trivial,trivial⟩
  rintro ⟨z,he⟩
  rw [he]
  simp only [loss,Sector.ionError,family,fieldRay]
  ring_nf
  simp

end

end DFT.Lattice.Bridge.Magnetization
