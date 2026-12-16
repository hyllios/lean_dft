/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Magnetization.Minimum

/-!
# Strict response to the staggered field

Read the binding energy and field from the ionic and triplet
amplitudes of a common ground ray. The variational inequalities
then become strict between distinct fields.

## Main results

* `shared` identifies the staggered field from the state.
* `strict` identifies it from the measured spin imbalance.
-/

namespace DFT.Lattice.Bridge.Magnetization

noncomputable section
open Real SpinBreaking
open scoped ComplexConjugate

variable {t U h g : ℝ} {s : Sector}

variable {k : ℝ}

theorem shared (ht : 0 < t) (hu : 0 < U) (hs : s.unit)
    (hh : s.biased t U h = -binding t U h)
    (hk : s.biased t U k = -binding t U k) : h = k := by
  obtain ⟨z,rfl⟩ := (ground_iff ht hu hs).mp hh
  obtain ⟨w,he⟩ := (ground_iff ht hu hs).mp hk
  have hn : z ≠ 0 := by
    intro hz
    rw [Sector.unit, ray_mass,hz] at hs
    simp at hs
  simp only [fieldRay,Sector.mk.injEq] at he
  obtain ⟨ha,_,hc,hd,_⟩ := he
  have hz : z = w := by linear_combination hc/2 + hd/2
  subst w
  have hi : ionicRatio t U h = ionicRatio t U k :=
    Complex.ofReal_injective (mul_right_cancel₀ hn ha)
  have hj : tripletRatio t U h = tripletRatio t U k :=
    Complex.ofReal_injective (add_left_cancel (mul_right_cancel₀ hn hc))
  have hp := binding_pos ht hu h
  have hq := binding_pos ht hu k
  rw [ionicRatio,ionicRatio,div_eq_div_iff (by positivity) (by positivity)] at hi
  have hx : binding t U h = binding t U k :=
    (add_left_cancel (mul_left_cancel₀ (by positivity : 2 * t ≠ 0) hi)).symm
  rw [tripletRatio,tripletRatio,hx] at hj
  exact (div_left_inj₀ hq.ne').mp hj

lemma trial (ht : 0 < t) (hu : 0 < U) (hne : h ≠ k) :
    -binding t U k < -binding t U h + (h - k) * staggered t U h := by
  obtain ⟨v,hv,he⟩ := ground_exists ht hu h
  have hm := (field_data ht hu hv he).2.2
  have hk := lt_of_le_of_ne (field_bound ht hu k hv)
    (fun hh => hne (shared ht hu hv he hh.symm))
  rw [← hm,← he]
  unfold Sector.biased at *
  linarith

theorem strict (ht : 0 < t) (hu : 0 < U) : StrictMono (staggered t U) := by
  intro h k hk
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hk.le)
  linarith [trial ht hu hk.ne,trial ht hu hk.ne']

end

end DFT.Lattice.Bridge.Magnetization
