/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Analysis.SphericalAverage
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# The Laplacian commutes with spherical averages

For `ψ` of class `C²` on a punctured ball `B_a(x₀) \ {x₀}` in a real inner product space of
dimension `d`, the spherical average `ψ̄(r) = ∫ ψ(x₀ + r ω) dσ(ω)` is `C²` on `(0, a)` and
`(Δψ)‾(r) = ψ̄''(r) + ((d - 1) / r) ψ̄'(r)`.

The proof uses no divergence theorem. For a skew-adjoint `A`, `exp(tA)` is a rotation, so
`t ↦ ∫ h(exp(tA) ω) dσ` is constant and `∫ Dh(ω)(A ω) dσ = 0` for every `h` of class `C¹` near
the sphere. Applied to `h(y) = Dψ(x₀ + r y)(A y)` with the generators
`A_{ij} x = ⟪e_i, x⟫ e_j - ⟪e_j, x⟫ e_i` and summed over `i, j`, this gives the identity.

## Main results

* `ForMathlib.integral_fderiv_skew`: `∫ Dh(ω)(A ω) dσ = 0` for skew-adjoint `A`.
* `ForMathlib.hasDerivAt_sphericalAvg`, `ForMathlib.hasDerivAt_deriv_sphericalAvg`:
  `ψ̄'(r) = ∫ Dψ(x₀ + r ω) ω dσ` and `ψ̄''(r) = sphericalAvg₂ ψ x₀ r = ∫ D²ψ(x₀ + r ω)(ω, ω) dσ`.
* `ForMathlib.hasDerivAt_integral_sphere`, `ForMathlib.continuousOn_integral_sphere`:
  differentiation and continuity of parametric integrals over the sphere.
* `ForMathlib.contDiffOn_sphericalAvg`: `ψ̄` is `C²` on `(0, a)`.
* `ForMathlib.sphericalAvg_laplacian`: `(Δψ)‾(r) = ψ̄''(r) + ((d - 1) / r) ψ̄'(r)`.
-/

namespace ForMathlib

open MeasureTheory Metric Set Filter Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "S" => sphere (0 : E) 1

/-! ### Parametric integrals over the sphere -/

omit [MeasurableSpace E] [BorelSpace E] in
lemma compactSpace_sphere : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)

omit [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ F] in
/-- A bound on a compact rectangle `closedBall t₀ ε × S` for a function continuous on `U × S`. -/
lemma exists_bound_sphere {φ : ℝ → S → F} {U : Set ℝ} (hU : IsOpen U) {t₀ : ℝ} (ht₀ : t₀ ∈ U)
    (hφ : ContinuousOn (fun p : ℝ × S => φ p.1 p.2) (U ×ˢ univ)) :
    ∃ ε > 0, closedBall t₀ ε ⊆ U ∧ ∃ C, ∀ t ∈ closedBall t₀ ε, ∀ ω, ‖φ t ω‖ ≤ C := by
  have := compactSpace_sphere (E := E)
  obtain ⟨ε, hε, hεU⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds ht₀)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t₀ ε).prod isCompact_univ).exists_bound_of_continuousOn
    (hφ.mono (prod_mono hεU subset_rfl))
  exact ⟨ε, hε, hεU, C, fun t ht ω => hC (t, ω) ⟨ht, mem_univ _⟩⟩

/-- **Differentiation under the sphere integral.** -/
lemma hasDerivAt_integral_sphere [Nontrivial E] {φ φ' : ℝ → S → F} {U : Set ℝ} (hU : IsOpen U)
    {t₀ : ℝ} (ht₀ : t₀ ∈ U) (hφ : ∀ t ∈ U, Continuous (φ t))
    (hφ' : ContinuousOn (fun p : ℝ × S => φ' p.1 p.2) (U ×ˢ univ))
    (hd : ∀ t ∈ U, ∀ ω, HasDerivAt (fun t => φ t ω) (φ' t ω) t) :
    HasDerivAt (fun t => ∫ ω, φ t ω ∂sphereMeasure E) (∫ ω, φ' t₀ ω ∂sphereMeasure E) t₀ := by
  obtain ⟨ε, hε, hεU, C, hC⟩ := exists_bound_sphere hU ht₀ hφ'
  have hcont' : Continuous (φ' t₀) :=
    hφ'.comp_continuous (continuous_const.prodMk continuous_id) fun ω => ⟨ht₀, mem_univ _⟩
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C)
    (ball_mem_nhds t₀ hε) ?_ (integrable_of_continuous_sphere (hφ t₀ ht₀))
    hcont'.aestronglyMeasurable ?_ (integrable_const C) ?_).2
  · filter_upwards [ball_mem_nhds t₀ hε] with t ht using
      (hφ t (hεU (ball_subset_closedBall ht))).aestronglyMeasurable
  · exact Eventually.of_forall fun ω t ht => hC t (ball_subset_closedBall ht) ω
  · exact Eventually.of_forall fun ω t ht => hd t (hεU (ball_subset_closedBall ht)) ω

/-- **Continuity of a parametric sphere integral.** -/
lemma continuousOn_integral_sphere [Nontrivial E] {φ : ℝ → S → F} {U : Set ℝ} (hU : IsOpen U)
    (hφ : ContinuousOn (fun p : ℝ × S => φ p.1 p.2) (U ×ˢ univ)) :
    ContinuousOn (fun t => ∫ ω, φ t ω ∂sphereMeasure E) U := by
  intro t₀ ht₀
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨ε, hε, hεU, C, hC⟩ := exists_bound_sphere hU ht₀ hφ
  have hcont : ∀ t ∈ U, Continuous (φ t) := fun t ht =>
    hφ.comp_continuous (continuous_const.prodMk continuous_id) fun ω => ⟨ht, mem_univ _⟩
  refine continuousAt_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const C) ?_
  · filter_upwards [ball_mem_nhds t₀ hε] with t ht using
      (hcont t (hεU (ball_subset_closedBall ht))).aestronglyMeasurable
  · filter_upwards [ball_mem_nhds t₀ hε] with t ht using
      Eventually.of_forall fun ω => hC t (ball_subset_closedBall ht) ω
  · refine Eventually.of_forall fun ω => ?_
    have := (hφ (t₀, ω) ⟨ht₀, mem_univ _⟩).continuousAt
      (prod_mem_nhds (hU.mem_nhds ht₀) univ_mem)
    exact ContinuousAt.comp (f := fun t : ℝ => (t, ω)) this (by fun_prop)

/-! ### Rotations generated by skew-adjoint maps -/

/-- The exponential of `E →L[ℝ] E` needs a normed `ℚ`-algebra structure. -/
noncomputable local instance : NormedAlgebra ℚ (E →L[ℝ] E) :=
  NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)

/-- The rotation `exp(t A)` for skew-adjoint `A`, as a linear isometry. -/
noncomputable def rotation {A : E →L[ℝ] E} (hA : A ∈ skewAdjoint (E →L[ℝ] E)) (t : ℝ) :
    E ≃ₗᵢ[ℝ] E :=
  Unitary.linearIsometryEquiv
    ⟨NormedSpace.exp (t • A), NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
      (skewAdjoint.smul_mem t hA)⟩

omit [MeasurableSpace E] [BorelSpace E] in
lemma rotation_apply {A : E →L[ℝ] E} (hA : A ∈ skewAdjoint (E →L[ℝ] E)) (t : ℝ) (x : E) :
    rotation hA t x = NormedSpace.exp (t • A) x := rfl

/-- **Infinitesimal rotation invariance**: for skew-adjoint `A` and `h` of class `C¹` on an open
set containing the unit sphere, `∫ Dh(ω)(A ω) dσ = 0`. -/
theorem integral_fderiv_skew [Nontrivial E] {A : E →L[ℝ] E} (hA : A ∈ skewAdjoint (E →L[ℝ] E))
    {h : E → F} {U : Set E} (hU : IsOpen U) (hSU : (S : Set E) ⊆ U) (hh : ContDiffOn ℝ 1 h U) :
    ∫ ω : S, fderiv ℝ h ω (A ω) ∂sphereMeasure E = 0 := by
  set ex : ℝ → E →L[ℝ] E := fun t => NormedSpace.exp (t • A)
  have hex_cont : Continuous ex :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  have hmem : ∀ t (ω : S), ex t ω ∈ U := fun t ω => hSU (by
    have := (sphereMap (rotation hA t) ω).2
    simpa [sphereMap, rotation_apply] using this)
  have hfd : ContinuousOn (fderiv ℝ h) U := hh.continuousOn_fderiv_of_isOpen hU le_rfl
  have hdiff : ∀ y ∈ U, HasFDerivAt h (fderiv ℝ h y) y := fun y hy =>
    ((hh.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hy)).hasFDerivAt
  set φ : ℝ → S → F := fun t ω => h (ex t ω)
  set φ' : ℝ → S → F := fun t ω => fderiv ℝ h (ex t ω) ((A * ex t) ω)
  have hpath : Continuous fun p : ℝ × S => ex p.1 (p.2 : E) :=
    (hex_cont.comp continuous_fst).clm_apply (continuous_subtype_val.comp continuous_snd)
  have hφ : ∀ t ∈ (univ : Set ℝ), Continuous (φ t) := fun t _ =>
    hh.continuousOn.comp_continuous ((hex_cont.comp continuous_const).clm_apply
      continuous_subtype_val) fun ω => hmem t ω
  have hφ' : ContinuousOn (fun p : ℝ × S => φ' p.1 p.2) (univ ×ˢ univ) := by
    refine Continuous.continuousOn ?_
    refine (hfd.comp_continuous hpath fun p => hmem p.1 p.2).clm_apply ?_
    exact ((continuous_const.mul hex_cont).comp continuous_fst).clm_apply
      (continuous_subtype_val.comp continuous_snd)
  have hd : ∀ t ∈ (univ : Set ℝ), ∀ ω : S, HasDerivAt (fun t => φ t ω) (φ' t ω) t := by
    intro t _ ω
    have h1 : HasDerivAt (fun t => ex t (ω : E)) ((A * ex t) ω) t := by
      have := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t).clm_apply
        (hasDerivAt_const t (ω : E))
      simpa using this
    exact (hdiff _ (hmem t ω)).comp_hasDerivAt t h1
  have hD := hasDerivAt_integral_sphere isOpen_univ (mem_univ 0) hφ hφ' hd
  have hconst :
      (fun t => ∫ ω, φ t ω ∂sphereMeasure E) = fun _ => ∫ ω : S, h ω ∂sphereMeasure E := by
    funext t
    exact integral_sphereMap (rotation hA t) (fun ω => h ω)
  rw [hconst] at hD
  have := hD.unique (hasDerivAt_const 0 _)
  simpa [φ', ex] using this

/-! ### Plane generators -/

/-- The generator `A_{uv} x = ⟪u, x⟫ v - ⟪v, x⟫ u` of rotations in the `(u, v)` plane. -/
noncomputable def planeGen (u v : E) : E →L[ℝ] E :=
  (innerSL ℝ u).smulRight v - (innerSL ℝ v).smulRight u

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp] lemma planeGen_apply (u v x : E) :
    planeGen u v x = inner ℝ u x • v - inner ℝ v x • u := by
  simp [planeGen]

omit [MeasurableSpace E] [BorelSpace E] in
lemma planeGen_mem_skewAdjoint (u v : E) : planeGen u v ∈ skewAdjoint (E →L[ℝ] E) := by
  rw [skewAdjoint.mem_iff, ContinuousLinearMap.star_eq_adjoint, eq_comm,
    ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  simp only [neg_apply, planeGen_apply, inner_neg_left, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [real_inner_comm v x, real_inner_comm u x]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DecidableEq ι] in
/-- `Σ_{i,j} B(A_{ij} ω, A_{ij} ω) = 2 ‖ω‖² Σ_k B(e_k, e_k) - 2 B(ω, ω)`. -/
lemma sum_bilin_planeGen (b : OrthonormalBasis ι ℝ E) (B : E →L[ℝ] E →L[ℝ] F) (ω : E) :
    ∑ i, ∑ j, B (planeGen (b i) (b j) ω) (planeGen (b i) (b j) ω) =
      (2 * ‖ω‖ ^ 2) • ∑ k, B (b k) (b k) - (2 : ℝ) • B ω ω := by
  set c : ι → ℝ := fun i => inner ℝ (b i) ω
  have hω : ∑ i, c i • b i = ω := b.sum_repr' ω
  have hn : ∑ i, c i * c i = ‖ω‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner ω ω]
    exact Finset.sum_congr rfl fun i _ => by simp only [c, real_inner_comm]
  have hB : ∑ i, ∑ j, (c i * c j) • B (b i) (b j) = B ω ω := by
    conv_rhs => rw [← hω]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
  have hexp : ∀ i j, B (planeGen (b i) (b j) ω) (planeGen (b i) (b j) ω) =
      (c i * c i) • B (b j) (b j) - (c i * c j) • B (b j) (b i) - (c j * c i) • B (b i) (b j) +
        (c j * c j) • B (b i) (b i) := by
    intro i j
    simp only [planeGen_apply, map_sub, map_smul, sub_apply, FunLike.coe_smul, Pi.smul_apply]
    module
  simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ i, ∑ j, (c i * c i) • B (b j) (b j) = ‖ω‖ ^ 2 • ∑ k, B (b k) (b k) := by
    rw [← hn, Finset.sum_smul]; simp_rw [Finset.smul_sum]
  have h4 : ∑ i, ∑ j, (c j * c j) • B (b i) (b i) = ‖ω‖ ^ 2 • ∑ k, B (b k) (b k) := by
    rw [Finset.sum_comm]; exact h1
  have h2 : ∑ i, ∑ j, (c i * c j) • B (b j) (b i) = B ω ω := by
    rw [Finset.sum_comm, ← hB]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  have h3 : ∑ i, ∑ j, (c j * c i) • B (b i) (b j) = B ω ω := by
    rw [← hB]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  rw [h1, h2, h3, h4]
  module

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `Σ_{i,j} L(A_{ij}² ω) = -2 (n - 1) L(ω)` for an orthonormal basis of `n` vectors. -/
lemma sum_lin_planeGen_sq (b : OrthonormalBasis ι ℝ E) (L : E →L[ℝ] F) (ω : E) :
    ∑ i, ∑ j, L (planeGen (b i) (b j) (planeGen (b i) (b j) ω)) =
      (-(2 * ((Fintype.card ι : ℝ) - 1))) • L ω := by
  set c : ι → ℝ := fun i => inner ℝ (b i) ω
  have hω : ∑ i, c i • b i = ω := b.sum_repr' ω
  have hL : ∑ i, c i • L (b i) = L ω := by
    conv_rhs => rw [← hω]
    simp only [map_sum, map_smul]
  have hδ : ∀ i j, inner ℝ (b i) (b j) = if i = j then (1 : ℝ) else 0 :=
    fun i j => orthonormal_iff_ite.mp b.orthonormal i j
  have hexp : ∀ i j, L (planeGen (b i) (b j) (planeGen (b i) (b j) ω)) =
      (c i * if i = j then (1 : ℝ) else 0) • L (b j) - c j • L (b j) - c i • L (b i) +
        (c j * if i = j then (1 : ℝ) else 0) • L (b i) := by
    intro i j
    by_cases h : i = j
    · subst h
      simp [planeGen_apply]
    · have h' : ¬ j = i := Ne.symm h
      simp only [planeGen_apply, hδ, h, h', ite_true, ite_false,
        map_sub, map_smul, mul_zero]
      module
  simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have e1 : ∑ i, ∑ j, (c i * if i = j then (1 : ℝ) else 0) • L (b j) = L ω := by
    rw [← hL]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_ite, ite_smul]
  have e4 : ∑ i, ∑ j, (c j * if i = j then (1 : ℝ) else 0) • L (b i) = L ω := by
    rw [← hL]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_ite, ite_smul]
  have e2 : ∑ _i : ι, ∑ j, c j • L (b j) = (Fintype.card ι : ℝ) • L ω := by
    rw [hL, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  have e3 : ∑ i : ι, ∑ _j : ι, c i • L (b i) = (Fintype.card ι : ℝ) • L ω := by
    rw [Finset.sum_comm]; exact e2
  rw [e1, e2, e3, e4]
  module

/-! ### Radial derivatives of the spherical average -/

section Radial

variable [Nontrivial E] {ψ : E → F} {x₀ : E} {a : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
lemma add_smul_mem_punctured {s : ℝ} (hs : s ∈ Ioo 0 a) (ω : S) :
    x₀ + s • (ω : E) ∈ ball x₀ a \ {x₀} := by
  have hn : ‖s • (ω : E)‖ = s := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs.1, norm_eq_of_mem_sphere, mul_one]
  refine ⟨?_, ?_⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hn]; exact hs.2
  · intro h
    have : s • (ω : E) = 0 := by simpa using congrArg (· - x₀) (mem_singleton_iff.mp h)
    rw [this, norm_zero] at hn; exact hs.1.ne hn

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Nontrivial E] in
lemma isOpen_punctured : IsOpen (ball x₀ a \ {x₀}) := isOpen_ball.sdiff isClosed_singleton

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
lemma hasDerivAt_path (ω : E) (t : ℝ) : HasDerivAt (fun t : ℝ => x₀ + t • ω) ω t := by
  simpa using ((hasDerivAt_id t).smul_const ω).const_add x₀

/-- **First radial derivative**: `ψ̄'(s) = ∫ Dψ(x₀ + s ω) ω dσ` on `(0, a)`. -/
theorem hasDerivAt_sphericalAvg (hψ : ContDiffOn ℝ 2 ψ (ball x₀ a \ {x₀})) {s : ℝ}
    (hs : s ∈ Ioo 0 a) :
    HasDerivAt (sphericalAvg ψ x₀)
      (∫ ω : S, fderiv ℝ ψ (x₀ + s • (ω : E)) ω ∂sphereMeasure E) s := by
  have hfd : ContinuousOn (fderiv ℝ ψ) (ball x₀ a \ {x₀}) :=
    hψ.continuousOn_fderiv_of_isOpen isOpen_punctured (by norm_num)
  have hc0 : ContinuousOn (fun p : ℝ × S => fderiv ℝ ψ (x₀ + p.1 • (p.2 : E))) (Ioo 0 a ×ˢ univ) :=
    hfd.comp (Continuous.continuousOn (by fun_prop)) fun p hp => add_smul_mem_punctured hp.1 p.2
  have hc : ContinuousOn (fun p : ℝ × S => fderiv ℝ ψ (x₀ + p.1 • (p.2 : E)) p.2)
      (Ioo 0 a ×ˢ univ) :=
    hc0.clm_apply (Continuous.continuousOn (by fun_prop))
  have hφ : ∀ t ∈ Ioo 0 a, Continuous (fun ω : S => ψ (x₀ + t • (ω : E))) := fun t ht =>
    hψ.continuousOn.comp_continuous (by fun_prop) fun ω => add_smul_mem_punctured ht ω
  have hdψ : DifferentiableOn ℝ ψ (ball x₀ a \ {x₀}) := hψ.differentiableOn two_ne_zero
  have hd : ∀ t ∈ Ioo 0 a, ∀ ω : S, HasDerivAt (fun t => ψ (x₀ + t • (ω : E)))
      (fderiv ℝ ψ (x₀ + t • (ω : E)) ω) t := by
    intro t ht ω
    have hdiff : HasFDerivAt ψ (fderiv ℝ ψ (x₀ + t • (ω : E))) (x₀ + t • (ω : E)) :=
      (hdψ.differentiableAt (isOpen_punctured.mem_nhds (add_smul_mem_punctured ht ω))).hasFDerivAt
    exact hdiff.comp_hasDerivAt t (hasDerivAt_path (ω : E) t)
  have key : HasDerivAt (fun t => ∫ ω : S, ψ (x₀ + t • (ω : E)) ∂sphereMeasure E)
      (∫ ω : S, fderiv ℝ ψ (x₀ + s • (ω : E)) ω ∂sphereMeasure E) s :=
    hasDerivAt_integral_sphere (φ := fun t (ω : S) => ψ (x₀ + t • (ω : E)))
      (φ' := fun t (ω : S) => fderiv ℝ ψ (x₀ + t • (ω : E)) ω) isOpen_Ioo hs hφ hc hd
  exact key

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
lemma contDiffOn_fderiv_punctured (hψ : ContDiffOn ℝ 2 ψ (ball x₀ a \ {x₀})) :
    ContDiffOn ℝ 1 (fderiv ℝ ψ) (ball x₀ a \ {x₀}) :=
  hψ.fderiv_of_isOpen isOpen_punctured (by norm_num)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
lemma continuousOn_second (hψ : ContDiffOn ℝ 2 ψ (ball x₀ a \ {x₀})) :
    ContinuousOn (fun p : ℝ × S => fderiv ℝ (fderiv ℝ ψ) (x₀ + p.1 • (p.2 : E)) p.2 p.2)
      (Ioo 0 a ×ˢ univ) := by
  have hfd2 : ContinuousOn (fderiv ℝ (fderiv ℝ ψ)) (ball x₀ a \ {x₀}) :=
    (contDiffOn_fderiv_punctured hψ).continuousOn_fderiv_of_isOpen isOpen_punctured le_rfl
  have hc0 : ContinuousOn (fun p : ℝ × S => fderiv ℝ (fderiv ℝ ψ) (x₀ + p.1 • (p.2 : E)))
      (Ioo 0 a ×ˢ univ) :=
    hfd2.comp (Continuous.continuousOn (by fun_prop)) fun p hp => add_smul_mem_punctured hp.1 p.2
  have hc1 : ContinuousOn (fun p : ℝ × S => fderiv ℝ (fderiv ℝ ψ) (x₀ + p.1 • (p.2 : E)) p.2)
      (Ioo 0 a ×ˢ univ) :=
    hc0.clm_apply (Continuous.continuousOn (by fun_prop))
  exact hc1.clm_apply (Continuous.continuousOn (by fun_prop))

/-- The candidate second radial derivative `∫ D²ψ(x₀ + s ω)(ω, ω) dσ`. -/
noncomputable def sphericalAvg₂ (ψ : E → F) (x₀ : E) (s : ℝ) : F :=
  ∫ ω : S, fderiv ℝ (fderiv ℝ ψ) (x₀ + s • (ω : E)) ω ω ∂sphereMeasure E

/-- **Second radial derivative**: `ψ̄''(s) = ∫ D²ψ(x₀ + s ω)(ω, ω) dσ` on `(0, a)`. -/
theorem hasDerivAt_deriv_sphericalAvg (hψ : ContDiffOn ℝ 2 ψ (ball x₀ a \ {x₀})) {s : ℝ}
    (hs : s ∈ Ioo 0 a) :
    HasDerivAt (deriv (sphericalAvg ψ x₀)) (sphericalAvg₂ ψ x₀ s) s := by
  have hψ1 := contDiffOn_fderiv_punctured hψ
  have hφ : ∀ t ∈ Ioo 0 a, Continuous (fun ω : S => fderiv ℝ ψ (x₀ + t • (ω : E)) ω) := by
    intro t ht
    have h0 : Continuous (fun ω : S => fderiv ℝ ψ (x₀ + t • (ω : E))) :=
      hψ1.continuousOn.comp_continuous (by fun_prop) fun ω => add_smul_mem_punctured ht ω
    exact h0.clm_apply continuous_subtype_val
  have hdψ1 : DifferentiableOn ℝ (fderiv ℝ ψ) (ball x₀ a \ {x₀}) := hψ1.differentiableOn one_ne_zero
  have hd : ∀ t ∈ Ioo 0 a, ∀ ω : S, HasDerivAt (fun t => fderiv ℝ ψ (x₀ + t • (ω : E)) ω)
      (fderiv ℝ (fderiv ℝ ψ) (x₀ + t • (ω : E)) ω ω) t := by
    intro t ht ω
    have hdiff : HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) (x₀ + t • (ω : E)))
        (x₀ + t • (ω : E)) :=
      (hdψ1.differentiableAt (isOpen_punctured.mem_nhds (add_smul_mem_punctured ht ω))).hasFDerivAt
    have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ ψ (x₀ + t • (ω : E)))
        (fderiv ℝ (fderiv ℝ ψ) (x₀ + t • (ω : E)) ω) t :=
      hdiff.comp_hasDerivAt t (hasDerivAt_path (ω : E) t)
    have h2 := HasDerivAt.clm_apply (c := fun t : ℝ => fderiv ℝ ψ (x₀ + t • (ω : E)))
      (u := fun _ : ℝ => (ω : E)) h1 (hasDerivAt_const t (ω : E))
    simpa using h2
  have hG : HasDerivAt (fun t => ∫ ω : S, fderiv ℝ ψ (x₀ + t • (ω : E)) ω ∂sphereMeasure E)
      (sphericalAvg₂ ψ x₀ s) s :=
    hasDerivAt_integral_sphere (φ := fun t (ω : S) => fderiv ℝ ψ (x₀ + t • (ω : E)) ω)
      (φ' := fun t (ω : S) => fderiv ℝ (fderiv ℝ ψ) (x₀ + t • (ω : E)) ω ω)
      isOpen_Ioo hs hφ (continuousOn_second hψ) hd
  refine hG.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht using (hasDerivAt_sphericalAvg hψ ht).deriv

lemma continuousOn_sphericalAvg₂ (hψ : ContDiffOn ℝ 2 ψ (ball x₀ a \ {x₀})) :
    ContinuousOn (sphericalAvg₂ ψ x₀) (Ioo 0 a) :=
  continuousOn_integral_sphere
    (φ := fun t (ω : S) => fderiv ℝ (fderiv ℝ ψ) (x₀ + t • (ω : E)) ω ω) isOpen_Ioo
    (continuousOn_second hψ)

/-- **The spherical average is `C²` on `(0, a)`.** -/
theorem contDiffOn_sphericalAvg (hψ : ContDiffOn ℝ 2 ψ (ball x₀ a \ {x₀})) :
    ContDiffOn ℝ 2 (sphericalAvg ψ x₀) (Ioo 0 a) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun s hs => (hasDerivAt_sphericalAvg hψ hs).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun s hs => (hasDerivAt_deriv_sphericalAvg hψ hs).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [contDiffOn_zero]
  exact (continuousOn_sphericalAvg₂ hψ).congr fun s hs =>
    (hasDerivAt_deriv_sphericalAvg hψ hs).deriv

/-! ### The Laplacian commutes with spherical averages -/

/-- **The Laplacian commutes with spherical averages**: for `ψ` of class `C²` on the punctured
ball `B_a(x₀) \ {x₀}` of a real inner product space of dimension `d` and `0 < r < a`,
`(Δψ)‾(r) = ψ̄''(r) + ((d - 1) / r) ψ̄'(r)`. -/
theorem sphericalAvg_laplacian (hψ : ContDiffOn ℝ 2 ψ (ball x₀ a \ {x₀})) {r : ℝ}
    (hr : r ∈ Ioo 0 a) :
    sphericalAvg (Laplacian.laplacian ψ) x₀ r = deriv (deriv (sphericalAvg ψ x₀)) r +
      (((Module.finrank ℝ E : ℝ) - 1) / r) • deriv (sphericalAvg ψ x₀) r := by
  rw [(hasDerivAt_deriv_sphericalAvg hψ hr).deriv, (hasDerivAt_sphericalAvg hψ hr).deriv]
  set b := stdOrthonormalBasis ℝ E
  set p : S → E := fun ω => x₀ + r • (ω : E)
  set B : S → E →L[ℝ] E →L[ℝ] F := fun ω => fderiv ℝ (fderiv ℝ ψ) (p ω)
  set L : S → E →L[ℝ] F := fun ω => fderiv ℝ ψ (p ω)
  have hp : ∀ ω, p ω ∈ ball x₀ a \ {x₀} := fun ω => add_smul_mem_punctured hr ω
  have hψ1 := contDiffOn_fderiv_punctured hψ
  have hB : Continuous B :=
    (hψ1.continuousOn_fderiv_of_isOpen isOpen_punctured le_rfl).comp_continuous
      (by fun_prop) hp
  have hL : Continuous L := hψ1.continuousOn.comp_continuous (by fun_prop) hp
  -- the left-hand side
  have hlap : sphericalAvg (Laplacian.laplacian ψ) x₀ r =
      ∫ ω : S, ∑ k, B ω (b k) (b k) ∂sphereMeasure E := by
    simp only [sphericalAvg, laplacian_eq_iteratedFDeriv_orthonormalBasis ψ b,
      iteratedFDeriv_two_apply]
    rfl
  -- infinitesimal rotation invariance in each plane
  have hrot : ∀ i j, ∫ ω : S, (r • B ω (planeGen (b i) (b j) ω) (planeGen (b i) (b j) ω) +
      L ω (planeGen (b i) (b j) (planeGen (b i) (b j) ω))) ∂sphereMeasure E = 0 := by
    intro i j
    set A := planeGen (b i) (b j)
    set U : Set E := (fun y : E => x₀ + r • y) ⁻¹' (ball x₀ a \ {x₀})
    have hU : IsOpen U := isOpen_punctured.preimage (by fun_prop)
    have hSU : (S : Set E) ⊆ U := fun y hy => add_smul_mem_punctured hr ⟨y, hy⟩
    set h : E → F := fun y => fderiv ℝ ψ (x₀ + r • y) (A y)
    have hh : ContDiffOn ℝ 1 h U :=
      (hψ1.comp (by fun_prop : ContDiff ℝ 1 (fun y : E => x₀ + r • y)).contDiffOn
        fun y hy => hy).clm_apply A.contDiff.contDiffOn
    have hD : ∀ ω : S, fderiv ℝ h ω (A ω) = r • B ω (A ω) (A ω) + L ω (A (A ω)) := by
      intro ω
      have h1 : HasFDerivAt (fderiv ℝ ψ) (B ω) (p ω) :=
        ((hψ1.differentiableOn one_ne_zero).differentiableAt
          (isOpen_punctured.mem_nhds (hp ω))).hasFDerivAt
      have h2 : HasFDerivAt (fun y : E => x₀ + r • y) (r • ContinuousLinearMap.id ℝ E) (ω : E) :=
        ((hasFDerivAt_id (ω : E)).const_smul r).const_add x₀
      have hc : HasFDerivAt (fun y : E => fderiv ℝ ψ (x₀ + r • y))
          ((B ω).comp (r • ContinuousLinearMap.id ℝ E)) (ω : E) := h1.comp (ω : E) h2
      rw [(hc.clm_apply A.hasFDerivAt).fderiv]
      simp only [add_apply, ContinuousLinearMap.coe_comp,
        Function.comp_apply, ContinuousLinearMap.flip_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.id_apply, map_smul]
      rw [add_comm]
    calc _ = ∫ ω : S, fderiv ℝ h ω (A ω) ∂sphereMeasure E :=
          integral_congr_ae (ae_of_all _ fun ω => (hD ω).symm)
      _ = 0 := integral_fderiv_skew (planeGen_mem_skewAdjoint _ _) hU hSU hh
  -- sum over all planes
  have hint : ∀ i j, Integrable (fun ω : S =>
      r • B ω (planeGen (b i) (b j) ω) (planeGen (b i) (b j) ω) +
        L ω (planeGen (b i) (b j) (planeGen (b i) (b j) ω))) (sphereMeasure E) :=
    fun i j => integrable_of_continuous_sphere (by fun_prop)
  have h0 : ∫ ω : S, ∑ i, ∑ j, (r • B ω (planeGen (b i) (b j) ω) (planeGen (b i) (b j) ω) +
      L ω (planeGen (b i) (b j) (planeGen (b i) (b j) ω))) ∂sphereMeasure E = 0 := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hint i j]
    exact Finset.sum_eq_zero fun j _ => hrot i j
  have hpt : ∀ ω : S, ∑ i, ∑ j, (r • B ω (planeGen (b i) (b j) ω) (planeGen (b i) (b j) ω) +
      L ω (planeGen (b i) (b j) (planeGen (b i) (b j) ω))) =
      r • ((2 : ℝ) • ∑ k, B ω (b k) (b k) - (2 : ℝ) • B ω ω ω) +
        (-(2 * ((Module.finrank ℝ E : ℝ) - 1))) • L ω ω := by
    intro ω
    simp only [Finset.sum_add_distrib, ← Finset.smul_sum]
    rw [sum_bilin_planeGen b (B ω) ω, sum_lin_planeGen_sq b (L ω) ω, norm_eq_of_mem_sphere ω,
      Fintype.card_fin]
    norm_num
  simp only [hpt] at h0
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  -- split the integral
  set T : S → F := fun ω => ∑ k, B ω (b k) (b k)
  set Y : S → F := fun ω => B ω ω ω
  set X : S → F := fun ω => L ω ω
  have hT : Integrable T (sphereMeasure E) := integrable_of_continuous_sphere (by fun_prop)
  have hY : Integrable Y (sphereMeasure E) := integrable_of_continuous_sphere (by fun_prop)
  have hX : Integrable X (sphereMeasure E) := integrable_of_continuous_sphere (by fun_prop)
  have h1 : r • ((2 : ℝ) • ∫ ω, T ω ∂sphereMeasure E - (2 : ℝ) • ∫ ω, Y ω ∂sphereMeasure E) +
      (-(2 * (d - 1))) • ∫ ω, X ω ∂sphereMeasure E = 0 := by
    have e1 : ∫ ω, (r • ((2 : ℝ) • T ω - (2 : ℝ) • Y ω) + (-(2 * (d - 1))) • X ω)
        ∂sphereMeasure E = ∫ ω, r • ((2 : ℝ) • T ω - (2 : ℝ) • Y ω) ∂sphereMeasure E +
          ∫ ω, (-(2 * (d - 1))) • X ω ∂sphereMeasure E :=
      integral_add (((hT.smul (2 : ℝ)).sub (hY.smul (2 : ℝ))).smul r) (hX.smul _)
    have e2 : ∫ ω, ((2 : ℝ) • T ω - (2 : ℝ) • Y ω) ∂sphereMeasure E =
        ∫ ω, (2 : ℝ) • T ω ∂sphereMeasure E - ∫ ω, (2 : ℝ) • Y ω ∂sphereMeasure E :=
      integral_sub (hT.smul (2 : ℝ)) (hY.smul (2 : ℝ))
    rw [← h0, e1, integral_smul, e2, integral_smul, integral_smul, integral_smul]
  rw [hlap]
  change ∫ ω, T ω ∂sphereMeasure E =
    ∫ ω, Y ω ∂sphereMeasure E + ((d - 1) / r) • ∫ ω, X ω ∂sphereMeasure E
  have hr0 : r ≠ 0 := hr.1.ne'
  rw [← sub_eq_zero]
  have key : ∫ ω, T ω ∂sphereMeasure E -
      (∫ ω, Y ω ∂sphereMeasure E + ((d - 1) / r) • ∫ ω, X ω ∂sphereMeasure E) =
      ((2 * r)⁻¹) • (r • ((2 : ℝ) • ∫ ω, T ω ∂sphereMeasure E -
        (2 : ℝ) • ∫ ω, Y ω ∂sphereMeasure E) +
        (-(2 * (d - 1))) • ∫ ω, X ω ∂sphereMeasure E) := by
    match_scalars <;> field_simp
  rw [key, h1, smul_zero]

end Radial

end ForMathlib
