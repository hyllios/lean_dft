/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean_dft contributors
-/
import QM.Schrodinger.Dirac.Core
import QM.Schrodinger.KatoRellich

/-! # Operators on the common punctured spinor domain -/

noncomputable section

open MeasureTheory Filter Set Topology SchwartzMap LineDeriv
open scoped SchwartzMap InnerProductSpace ContDiff LineDeriv Real ComplexConjugate

namespace QM.Schrodinger.Dirac

/-- Inclusion of the test domain into the Hilbert space. -/
def inc : core →ₗ[ℂ] H := J.toLinearMap.comp core.subtype

lemma injective_inc : Function.Injective inc :=
  inj_J.comp Subtype.val_injective

/-- Turn an action on test spinors into a densely defined operator. -/
def op (A : core →ₗ[ℂ] H) : H →ₗ.[ℂ] H where
  domain := inc.range
  toFun := A.comp (LinearEquiv.ofInjective inc injective_inc).symm.toLinearMap

lemma op_apply (A : core →ₗ[ℂ] H) (f : core) (h : J f.val ∈ (op A).domain) :
    op A ⟨J f.val, h⟩ = A f :=
  congrArg A ((LinearEquiv.ofInjective inc injective_inc).symm_apply_apply f)

lemma op_dense (A : core →ₗ[ℂ] H) : (op A).HasDenseDomain := by
  intro x
  refine dense_J.induction_on x isClosed_closure fun f ↦ ?_
  exact mem_closure_of_tendsto (cutoff_strong f)
    (Eventually.of_forall fun n ↦ ⟨truncate f n, rfl⟩)

lemma op_symmetric (A : core →ₗ[ℂ] H)
    (h : ∀ f g : core, ⟪A f, J g.val⟫_ℂ = ⟪J f.val, A g⟫_ℂ) : (op A).IsSymmetric := by
  rintro ⟨_, f, rfl⟩ ⟨_, g, rfl⟩
  change ⟪op A ⟨J f.val, _⟩, J g.val⟫_ℂ = ⟪J f.val, op A ⟨J g.val, _⟩⟫_ℂ
  rw [op_apply A f ⟨f, rfl⟩, op_apply A g ⟨g, rfl⟩, h]


/-- Restrict a Schwartz endomorphism to the punctured core. -/
def restrictOp (A : Test →ₗ[ℂ] Test) := op (J.toLinearMap.comp (A.comp core.subtype))

private lemma shifted (A : Test →ₗ[ℂ] Test) (z : ℂ) (f : core) :
    J (A f.val) - z • J f.val ∈ (restrictOp A - z • 1).toFun.range := by
  let B := J.toLinearMap.comp (A.comp core.subtype)
  refine ⟨⟨J f.val, ⟨⟨f, rfl⟩, Submodule.mem_top⟩⟩, ?_⟩
  change op B ⟨J f.val, ⟨f, rfl⟩⟩ - z • J f.val = _
  rw [op_apply B f ⟨f, rfl⟩]
  rfl

private lemma defect (A : Test →ₗ[ℂ] Test)
    (ht : ∀ f, Tendsto (fun n ↦ J (A (truncate f n).val)) atTop (𝓝 (J (A f))))
    (hs : ∀ f, ∃ g, A (A g) + g = f) (z : ℂ) (hz : z * z = -1) :
    (restrictOp A).defectNumber z = 0 := by
  let U := (restrictOp A - z • 1).toFun.range
  change Module.rank ℂ ↥(Uᗮ) = 0
  rw [Submodule.rank_eq_zero, ← Submodule.orthogonal_closure,
    Submodule.orthogonal_eq_bot_iff, ← Submodule.dense_iff_topologicalClosure_eq_top]
  intro x
  refine dense_J.induction_on x isClosed_closure fun f ↦ ?_
  obtain ⟨g, rfl⟩ := hs f
  let u := A g + z • g
  have he : J (A (A g) + g) = J (A u) - z • J u := by
    simp only [u, map_add, map_smul, smul_add, smul_smul, hz, neg_one_smul]
    abel
  rw [he]
  exact mem_closure_of_tendsto ((ht u).sub ((cutoff_strong u).const_smul z))
    (Eventually.of_forall fun n ↦ shifted A z (truncate u n))

/-- The factorization at the two imaginary spectral parameters gives a criterion
for essential self-adjointness directly on the punctured domain. -/
theorem essential_of_square (A : Test →ₗ[ℂ] Test)
    (hsym : ∀ f g, ⟪J (A f), J g⟫_ℂ = ⟪J f, J (A g)⟫_ℂ)
    (ht : ∀ f, Tendsto (fun n ↦ J (A (truncate f n).val)) atTop (𝓝 (J (A f))))
    (hs : ∀ f, ∃ g, A (A g) + g = f) :
    (restrictOp A).IsEssentiallySelfAdjoint :=
  (op_symmetric (J.toLinearMap.comp (A.comp core.subtype)) (fun f g ↦ hsym f.val g.val))
    |>.isEssentiallySelfAdjoint_of_defectNumber_eq_zero
    (op_dense _) (defect A ht hs _ Complex.I_mul_I)
    (defect A ht hs _ (by rw [neg_mul_neg, Complex.I_mul_I]))

end QM.Schrodinger.Dirac
end
