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
* `Matrix.exists_unitary_of_total_gram` allows arbitrary total families in a Hilbert space.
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

open scoped InnerProductSpace
open Submodule in
/-- Equal Gram entries on two total families determine a unitary even for
infinite, redundant sets of generators. -/
theorem Matrix.exists_unitary_of_total_gram {𝕜 V ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
    (x y : ι → V) (h : ∀ i j, ⟪x i, x j⟫_𝕜 = ⟪y i, y j⟫_𝕜)
    (hx : (span 𝕜 (Set.range x)).topologicalClosure = ⊤)
    (hy : (span 𝕜 (Set.range y)).topologicalClosure = ⊤) :
    ∃ U : V ≃ₗᵢ[𝕜] V, ∀ i, U (x i) = y i := by
  let z := fun i => (x i, y i)
  let L := span 𝕜 (Set.range z)
  have he (v : V × V) (hv : v ∈ L) :
      ∀ w ∈ L, ⟪v.1, w.1⟫_𝕜 = ⟪v.2, w.2⟫_𝕜 := by
    induction hv using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i, rfl⟩ := hu
      intro w hw
      induction hw using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨j, rfl⟩ := hv
        exact h i j
      | zero => simp
      | add u v _ _ hu hv => simp only [Prod.fst_add, Prod.snd_add, inner_add_right, hu, hv]
      | smul a u _ hu => simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_right, hu]
    | zero => simp
    | add u v _ _ hu hv =>
      intro w hw
      simp only [Prod.fst_add, Prod.snd_add, inner_add_left, hu w hw, hv w hw]
    | smul a u _ hu =>
      intro w hw
      simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_left, hu w hw]
  let G := L.topologicalClosure
  have hn : (G : Set (V × V)) ⊆ {v | ‖v.1‖ = ‖v.2‖} := by
    refine closure_minimal ?_ (isClosed_eq continuous_fst.norm continuous_snd.norm)
    intro v hv
    change ‖v.1‖ = ‖v.2‖
    rw [norm_eq_sqrt_re_inner (𝕜 := 𝕜), norm_eq_sqrt_re_inner (𝕜 := 𝕜) v.2, he v hv v hv]
  have : IsClosed (G : Set (V × V)) := L.isClosed_topologicalClosure
  have : CompleteSpace G := IsClosed.completeSpace_coe
  let p : G →ₗᵢ[𝕜] V :=
    { (LinearMap.fst 𝕜 V V).comp G.subtype with
      norm_map' := by
        intro v
        change ‖v.val.1‖ = ‖v.val‖
        rw [Prod.norm_def, show ‖v.val.1‖ = ‖v.val.2‖ from hn v.property, max_self] }
  let q : G →ₗᵢ[𝕜] V :=
    { (LinearMap.snd 𝕜 V V).comp G.subtype with
      norm_map' := by
        intro v
        change ‖v.val.2‖ = ‖v.val‖
        rw [Prod.norm_def, show ‖v.val.1‖ = ‖v.val.2‖ from hn v.property, max_self] }
  let g (i : ι) : G := ⟨z i, L.le_topologicalClosure (subset_span (Set.mem_range_self i))⟩
  have surj (r : G →ₗᵢ[𝕜] V) (u : ι → V) (hr : ∀ i, r (g i) = u i)
      (hu : (span 𝕜 (Set.range u)).topologicalClosure = ⊤) : Function.Surjective r := by
    suffices LinearMap.range r.toLinearMap = ⊤ from LinearMap.range_eq_top.mp this
    apply top_unique
    rw [← hu]
    refine topologicalClosure_minimal _ (span_le.mpr ?_) r.isometry.isClosedEmbedding.isClosed_range
    rintro _ ⟨i, rfl⟩
    exact ⟨g i, hr i⟩
  let P := LinearIsometryEquiv.ofSurjective p (surj p x (fun _ => rfl) hx)
  let Q := LinearIsometryEquiv.ofSurjective q (surj q y (fun _ => rfl) hy)
  refine ⟨P.symm.trans Q, fun i => ?_⟩
  change Q (P.symm (P (g i))) = y i
  rw [P.symm_apply_apply]
  rfl
