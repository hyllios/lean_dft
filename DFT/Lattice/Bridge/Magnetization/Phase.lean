/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Magnetization.Circle

/-!
# Realizing the whole circle by changing a relative phase

Choose the polarized amplitude real and nonnegative. The phase
of the central component can then be read directly in the
measured transverse spin difference.

## Main results

* `pure_iff` gives both directions, including the two endpoints.
-/

namespace DFT.Lattice.Bridge.Magnetization

noncomputable section
open Real SpinBreaking
open scoped ComplexConjugate

variable {t U h g : ℝ} {s : Sector}

variable {M : ℝ} {w : ℂ}

def Pure (t U h M : ℝ) (w : ℂ) : Prop :=
  ∃ s, Upper t U h s ∧ total s = M ∧ coherence s = w

lemma norm_amp {a : ℝ} : ‖amp a‖ = √a := by
  rw [amp,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]

theorem pure_iff (ht : 0 < t) (hu : 0 < U) :
    Pure t U h M w ↔ M ∈ Set.Icc (0 : ℝ) 1 ∧
      2 * mixing t U h * ‖w‖ ^ 2 = M * (1 - M) := by
  constructor
  · rintro ⟨s,hs,rfl,rfl⟩
    exact ⟨(crossing_data ht hu hs).1,(crossing_data ht hu hs).2.1⟩
  rintro ⟨⟨h₀,h₁⟩,he⟩
  have hp := mix_positive t U h
  let a := (1 - M) / (2 * mixing t U h)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr h₁) (by positivity)
  have hh : √M * √a = ‖w‖ := by
    have hw : (√M * √a) ^ 2 = ‖w‖ ^ 2 := by
      rw [mul_pow,Real.sq_sqrt h₀,Real.sq_sqrt ha]
      unfold a
      rw [← mul_div_assoc,div_eq_iff (by positivity)]
      linarith
    nlinarith [show 0 ≤ √M * √a by positivity,norm_nonneg w]
  obtain ⟨u,hu',hw⟩ := Complex.exists_norm_mul_eq_self w
  refine ⟨family t U h (u * amp a) (amp M) 0,(upper_iff ht hu).mpr
    ⟨?_,_,_,rfl⟩,?_,?_⟩
  · rw [family_unit,norm_mul,hu',one_mul,amp_sq ha,amp_sq h₀,norm_zero]
    unfold a
    rw [mul_div_cancel₀ _ (by positivity)]
    ring
  · change ‖amp M‖ ^ 2 - ‖(0 : ℂ)‖ ^ 2 = M
    rw [amp_sq h₀]
    simp
  rw [family_coherence,amp,amp,Complex.conj_ofReal,mul_left_comm,← Complex.ofReal_mul,hh,hw]

end

end DFT.Lattice.Bridge.Magnetization
