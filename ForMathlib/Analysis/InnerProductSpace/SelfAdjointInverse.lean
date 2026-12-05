/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Symmetric

/-!
# Self-adjoint inverse on the range of a bounded symmetric injection

## Main results

* `shiftedInverse_isSelfAdjoint` constructs the unbounded inverse with a real energy shift.
-/

noncomputable section

namespace ForMathlib

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (K : H →L[ℂ] H) (hi : Function.Injective K) (d : ℝ)

/-- The inverse on its natural range domain, minus a real scalar. -/
def shiftedInverse : H →ₗ.[ℂ] H where
  domain := K.range
  toFun := (LinearEquiv.ofInjective K.toLinearMap hi).symm.toLinearMap -
    (d : ℂ) • K.range.subtype

theorem shiftedInverse_apply (x : H) :
    shiftedInverse K hi d ⟨K x, ⟨x, rfl⟩⟩ = x - (d : ℂ) • K x := by
  change (LinearEquiv.ofInjective K.toLinearMap hi).symm
    (LinearEquiv.ofInjective K.toLinearMap hi x) - _ = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem shiftedInverse_isSelfAdjoint [CompleteSpace H] (hs : K.IsSymmetric) :
    IsSelfAdjoint (shiftedInverse K hi d) := by
  have symm (x y : H) : ⟪K x,y⟫_ℂ = ⟪x,K y⟫_ℂ := hs x y
  let T := shiftedInverse K hi d
  have hd : Dense (T.domain : Set H) := by
    change Dense (K.toLinearMap.range : Set H)
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      hs.orthogonal_range, LinearMap.ker_eq_bot]
    exact hi
  have formal : T.IsFormalAdjoint T := by
    rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩
    change ⟪shiftedInverse K hi d ⟨K x, ⟨x,rfl⟩⟩, K y⟫_ℂ =
      ⟪K x, shiftedInverse K hi d ⟨K y, ⟨y,rfl⟩⟩⟫_ℂ
    rw [shiftedInverse_apply, shiftedInverse_apply, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, symm x y]
    simp
  have hle := formal.le_adjoint hd
  apply Eq.symm
  apply LinearPMap.eq_of_le_of_domain_eq hle
  apply le_antisymm hle.1
  intro y hy
  let w := T.adjoint ⟨y,hy⟩
  refine ⟨w + (d : ℂ) • y, ?_⟩
  apply ext_inner_right ℂ
  intro z
  have hh := T.adjoint_isFormalAdjoint hd ⟨y,hy⟩ ⟨K z, ⟨z,rfl⟩⟩
  change ⟪w,K z⟫_ℂ = ⟪y,shiftedInverse K hi d _⟫_ℂ at hh
  rw [shiftedInverse_apply, inner_sub_right, inner_smul_right] at hh
  change ⟪K (w + (d : ℂ) • y),z⟫_ℂ = ⟪y,z⟫_ℂ
  rw [symm (w + (d : ℂ) • y) z, inner_add_left, inner_smul_left, hh]
  simp

end ForMathlib
