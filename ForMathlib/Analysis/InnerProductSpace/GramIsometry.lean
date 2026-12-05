/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Unitary realization of equal Gram matrices

## Main results

* `Matrix.exists_linearIsometryEquiv_of_gram_eq` extends the correspondence between
  two finite families in the same finite-dimensional inner product space to an isometry.
-/

open Matrix

/-- Two families with equal Gram matrices differ by a linear isometric automorphism,
including when either family is linearly dependent. -/
theorem Matrix.exists_linearIsometryEquiv_of_gram_eq {𝕜 V ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V] [Finite ι]
    (x y : ι → V) (h : gram 𝕜 x = gram 𝕜 y) :
    ∃ U : V ≃ₗᵢ[𝕜] V, ∀ i, U (x i) = y i := by
  classical
  let := Fintype.ofFinite ι
  let synth (v : ι → V) : (ι → 𝕜) →ₗ[𝕜] V :=
    ∑ i, (LinearMap.proj i : (ι → 𝕜) →ₗ[𝕜] 𝕜).smulRight (v i)
  have apply_synth (v : ι → V) (a : ι → 𝕜) : synth v a = ∑ i, a i • v i := by
    simp [synth, LinearMap.sum_apply]
  have norms (a : ι → 𝕜) : ‖synth y a‖ = ‖synth x a‖ := by
    have eq := congrArg (fun A : Matrix ι ι 𝕜 => star a ⬝ᵥ A *ᵥ a) h
    simp only [star_dotProduct_gram_mulVec, ← apply_synth, inner_self_eq_norm_sq_to_K] at eq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast eq.symm)
  obtain ⟨r, hr⟩ := (synth x).rangeRestrict.exists_rightInverse_of_surjective
    (synth x).range_rangeRestrict
  have right (v : LinearMap.range (synth x)) : synth x (r v) = v :=
    congrArg Subtype.val (LinearMap.congr_fun hr v)
  let L : LinearMap.range (synth x) →ₗᵢ[𝕜] V :=
    { (synth y).comp r with norm_map' := fun v => (norms (r v)).trans (by rw [right]; rfl) }
  let U := LinearIsometryEquiv.ofSurjective L.extend
    (LinearMap.surjective_of_injective L.extend.injective)
  refine ⟨U, fun i => ?_⟩
  let a : ι → 𝕜 := Pi.single i (1 : 𝕜)
  have single (v : ι → V) : synth v a = v i := by simp [apply_synth, a, Pi.single_apply]
  rw [← single x, ← single y]
  let v := (synth x).rangeRestrict a
  change L.extend (v : V) = _
  rw [L.extend_apply]
  change synth y (r v) = synth y a
  apply sub_eq_zero.mp
  rw [← map_sub, ← norm_eq_zero, norms, map_sub, right]
  simp [v]
