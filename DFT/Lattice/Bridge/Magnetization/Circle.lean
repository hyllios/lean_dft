/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Magnetization.Transverse

/-!
# Transverse spin of pure states at the upper crossing

The difference of the two measured transverse entries gives the
relative coherence between the polarized and unpolarized vectors.

## Main results

* `crossing_data` measures both transverse entries and their radius.
* `noncollinear` rules out diagonal local matrices at fractional spin.
-/

namespace DFT.Lattice.Bridge.Magnetization

noncomputable section
open Real SpinBreaking
open scoped ComplexConjugate

variable {t U h g : ℝ} {s : Sector}

def coherence (s : Sector) := (transverse s 1 3 - transverse s 0 2) / 2

def Upper (t U h : ℝ) (s : Sector) : Prop :=
  s.unit ∧ energy s t U h (binding t U h) = -edge t U h (binding t U h)

lemma family_coherence (t U h : ℝ) (z p : ℂ) :
    coherence (family t U h z p 0) = conj p * z := by
  rw [coherence,spin_right,spin_left]
  simp only [family,fieldRay]
  ring

lemma upper_iff (ht : 0 < t) (hu : 0 < U) :
    Upper t U h s ↔ s.unit ∧ ∃ z p, s = family t U h z p 0 := by
  have hp := binding_pos ht hu h
  have he : edge t U h (binding t U h) = binding t U h := by simp [edge,abs_of_pos hp]
  constructor
  · rintro ⟨hs,hg⟩
    obtain ⟨⟨z,hz⟩,_,_,hq⟩ := (ground ht hu hs).mp hg
    rw [hq.resolve_left (by linarith)] at hz
    exact ⟨hs,z,s.p,hz⟩
  rintro ⟨hs,z,p,rfl⟩
  exact ⟨hs,(ground ht hu hs).mpr ⟨⟨z,rfl⟩,.inl he,.inl he,.inr rfl⟩⟩

theorem crossing_data (ht : 0 < t) (hu : 0 < U) (hs : Upper t U h s) :
    total s ∈ Set.Icc (0 : ℝ) 1 ∧
    2 * mixing t U h * ‖coherence s‖ ^ 2 = total s * (1 - total s) ∧
    transverse s 0 2 = -(1 - (tripletRatio t U h : ℂ)) * coherence s ∧
    transverse s 1 3 = (1 + (tripletRatio t U h : ℂ)) * coherence s := by
  obtain ⟨hn,z,p,rfl⟩ := (upper_iff ht hu).mp hs
  have he := (family_unit _ _ _ _ _ _).mp hn
  rw [norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at he
  have hp := mix_positive t U h
  rw [family_coherence,spin_left,spin_right,
    show total (family t U h z p 0) = ‖p‖ ^ 2 by simp [family,total]]
  refine ⟨⟨sq_nonneg _,by nlinarith [mul_nonneg hp.le (sq_nonneg ‖z‖)]⟩,?_,?_,?_⟩
  · rw [norm_mul,Complex.norm_conj,mul_pow]
    linear_combination ‖p‖ ^ 2 * he
  · simp only [family,fieldRay]
    ring
  simp only [family,fieldRay]
  ring

theorem noncollinear (ht : 0 < t) (hu : 0 < U) (hs : Upper t U h s)
    (h₀ : 0 < total s) (h₁ : total s < 1) :
    transverse s 0 2 ≠ 0 ∨ transverse s 1 3 ≠ 0 := by
  by_contra! hh
  have he := (crossing_data ht hu hs).2.1
  exact (mul_pos h₀ (sub_pos.mpr h₁)).ne' (by simpa [coherence,hh.1,hh.2] using he.symm)

end

end DFT.Lattice.Bridge.Magnetization
