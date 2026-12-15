/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import ForMathlib.Analysis.InnerProductSpace.BottomSpectrum

/-! # Attainment of the form bound on the operator domain -/

open scoped LinearPMap InnerProductSpace

namespace ForMathlib

/-- At equality in the form bound the resolvent one unit below fixes the vector. -/
theorem eigen_of_form_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {E : ℝ}
    (hE : ∀ x : A.domain, E * ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), A x⟫_ℂ).re)
    (x : A.domain) (he : (⟪(x : H), A x⟫_ℂ).re = E * ‖(x : H)‖ ^ 2) :
    A x = (E : ℂ) • (x : H) := by
  obtain ⟨y, hy⟩ := exists_sub_smul_eq hA hE (c := E - 1) (by linarith) (x : H)
  have h := two_mul_norm_sq_le hA hE x y hy
  rw [he, sub_self] at h
  have hh : x = y := by
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg ((x : H) - y)]
  subst y
  push_cast at hy
  rw [sub_smul, one_smul] at hy
  exact sub_eq_iff_eq_add.mp hy |>.trans (by abel)

end ForMathlib
