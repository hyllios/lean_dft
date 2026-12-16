/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Onsite.Tilt

/-!
# The complete two-site domain without spin constraints

A spin-scalar solution accounts for equal charge radii. For unequal
radii one must use the additional region given by the sum bound.
The construction first chooses real nonnegative pair amplitudes
and then restores both phases.

## Main results

* `site_completion` is the unrestricted projection criterion.
* `site_vacuum` characterizes all four onsite observations of a vacuum.
-/

namespace DFT.Lattice.Bridge.Onsite

noncomputable section
open Matrix QM.ManyBody

variable {γ α : Mat} {p q : ℝ} {a b : ℂ}

lemma LocalData.toSite (h : LocalData γ α p q a b) : SiteData γ α p q a b := by
  refine ⟨?_,?_,h.siteA,h.siteB⟩
  · rw [h.a₀,h.a₁,two_mul]
  · rw [h.b₀,h.b₁,two_mul]

lemma SiteData.rephase {s : Phases} (h : SiteData γ α p q a b) (hs : ∀ i, ‖s i‖ = 1) :
    SiteData (rotateN s γ) (rotateA s α) p q (s 1 * a * s 0) (s 3 * b * s 2) := by
  have he (i : Fin 4) : rotateN s γ i i = γ i i := by
    rw [rotateN, Matrix.of_apply, mul_comm, ← mul_assoc, unit_phase _ (hs _),one_mul]
  refine ⟨by rw [he,he,h.leftCharge],by rw [he,he,h.rightCharge],?_,?_⟩
  · simp [rotateA,h.leftPair]
  · simp [rotateA,h.rightPair]

theorem site_completion :
    (∃ γ α, Projector γ α ∧ SiteData γ α p q a b) ↔ Region p q a b := by
  constructor
  · rintro ⟨γ,α,h,d⟩
    exact necessary h d
  rintro (⟨he,hp⟩ | hs)
  · have hd : defect p a = defect q b ∧ 0 ≤ defect p a := by
      rw [defect_radius,defect_radius,← he]
      exact ⟨rfl,by nlinarith [radius_nonneg p a]⟩
    obtain ⟨γ,α,h,d⟩ := completion_iff.mpr hd
    exact ⟨γ,α,h,d.toSite⟩
  obtain ⟨γ,α,h,d⟩ := exchanged hs
  obtain ⟨x,hx,ha⟩ := Complex.exists_norm_mul_eq_self a
  obtain ⟨y,hy,hb⟩ := Complex.exists_norm_mul_eq_self b
  let s : Phases := ![1,x,1,y]
  have hu : ∀ i, ‖s i‖ = 1 := by intro i; fin_cases i <;> simp [s,hx,hy]
  exact ⟨_,_,h.rephase hu,by simpa [s,ha,hb] using d.rephase hu⟩

theorem site_vacuum :
    (∃ (Ψ : Fock 4) (U : Doubled), IsBogoliubovVacuum Ψ U ∧
      SiteData (rdm1 Ψ) (pairingMatrix (fockDensity Ψ)) p q a b) ↔ Region p q a b := by
  rw [← site_completion]
  constructor
  · rintro ⟨Ψ,U,h,d⟩
    have hp := h.projector
    rw [generalizedRDM_blocks h.unit] at hp
    exact ⟨_,_,⟨rdm1_isHermitian _,pairingMatrix_transpose _,hp⟩,d⟩
  rintro ⟨γ,α,h,d⟩
  obtain ⟨Ψ,U,hv,rfl,rfl⟩ := h.realize
  exact ⟨Ψ,U,hv,d⟩

end

end DFT.Lattice.Bridge.Onsite
