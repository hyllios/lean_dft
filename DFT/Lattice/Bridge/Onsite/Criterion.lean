/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import DFT.Lattice.Bridge.Onsite.Phase
import DFT.Lattice.Bridge.Onsite.RealBlocks

/-!
# Exact criterion for two spin-scalar sites

The two nonnegative local defects must agree. Real coherent
completions suffice up to local phases. Both the field and the
intersite part of the density matrix are unrestricted.

## Main results

* `completion_iff` gives the projection criterion for complex amplitudes.
* `vacuum_iff` identifies the same domain for Bogoliubov vacua.
-/

namespace DFT.Lattice.Bridge.Onsite

noncomputable section
open Matrix QM.ManyBody

variable {p q : ℝ} {a b : ℂ}

private lemma remove_phase (p : ℝ) (a : ℂ) : defect p ‖a‖ = defect p a := by
  simp [defect, Complex.norm_real]

theorem completion_iff :
    (∃ γ α, Projector γ α ∧ LocalData γ α p q a b) ↔
      defect p a = defect q b ∧ 0 ≤ defect p a := by
  constructor
  · rintro ⟨γ,α,h,d⟩
    exact balance h d
  rintro ⟨he,hd⟩
  obtain ⟨x,y,h⟩ := parameters (p := p) (q := q) (a := ‖a‖) (b := ‖b‖)
    (by simpa only [remove_phase] using he) (by rwa [remove_phase])
  obtain ⟨c,hc,ha⟩ := Complex.exists_norm_mul_eq_self a
  obtain ⟨d,hd,hb⟩ := Complex.exists_norm_mul_eq_self b
  let s : Phases := ![1,c,1,d]
  have hs : ∀ i, ‖s i‖ = 1 := by intro i; fin_cases i <;> simp [s,hc,hd]
  refine ⟨_,_,(real_projection h).rephase hs,?_⟩
  have hw := (real_data p q ‖a‖ ‖b‖ x y).rephase hs
  simpa [s, ha, hb] using hw

theorem vacuum_iff :
    (∃ (Ψ : Fock 4) (U : Doubled), IsBogoliubovVacuum Ψ U ∧
      LocalData (rdm1 Ψ) (pairingMatrix (fockDensity Ψ)) p q a b) ↔
      defect p a = defect q b ∧ 0 ≤ defect p a := by
  rw [← completion_iff]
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
