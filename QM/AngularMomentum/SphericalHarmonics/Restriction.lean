/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Analysis.SphereIntegral
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Topology.ContinuousMap.Algebra
import Physlib.SpaceAndTime.Space.Integrals.Basic
import QM.AngularMomentum.Orbital

/-!
# Restriction of harmonic polynomials to the unit 2-sphere `S²`

Stage A of spherical harmonics (A4++). We define the unit 2-sphere
`S2 = Metric.sphere (0 : Space 3) 1`, its unnormalised surface area measure `σ = volume.toSphere`
with `σ(S²) = 4π`, and the restriction map `sphRestrict : Poly3 →ₗ[ℂ] C(S2, ℂ)` sending a complex
polynomial `p(x, y, z)` to its evaluation on `S²`. Because a homogeneous polynomial scales as
`p(r ω) = r^l p(ω)`, restriction is injective on `P_l` and hence maps `harmonic l` isomorphically
onto the `(2l + 1)`-dimensional subspace `sphericalHarmonics l ≤ C(S2, ℂ)`.

## Main definitions

* `QM.AngularMomentum.SphericalHarmonics.S2`: the unit 2-sphere in `Space 3`.
* `QM.AngularMomentum.SphericalHarmonics.σ`: the unnormalised surface measure `volume.toSphere`.
* `QM.AngularMomentum.SphericalHarmonics.sphRestrict`: polynomial restriction
  `Poly3 →ₗ[ℂ] C(S2, ℂ)`.
* `QM.AngularMomentum.SphericalHarmonics.sphericalHarmonics`: image of `harmonic l` in
  `C(S2, ℂ)`.

## Main results

* `QM.AngularMomentum.SphericalHarmonics.σ_univ`: `σ Set.univ = ENNReal.ofReal (4 * Real.pi)`.
* `QM.AngularMomentum.SphericalHarmonics.sphRestrict_apply`: pointwise evaluation formula.
* `QM.AngularMomentum.SphericalHarmonics.sphRestrict_injOn_homogeneous`: injectivity on `P_l`.
* `QM.AngularMomentum.SphericalHarmonics.finrank_sphericalHarmonics`:
  `dim(sphericalHarmonics l) = 2l + 1`.
-/

namespace QM.AngularMomentum.SphericalHarmonics

open MeasureTheory Metric MvPolynomial Module Complex
open scoped Pointwise

/-- The unit 2-sphere in `Space 3`. -/
noncomputable abbrev S2 : Set (Space 3) := Metric.sphere (0 : Space 3) 1

/-- The unnormalised surface area measure on `S2`: `volume.toSphere`, with total mass `4π`. -/
noncomputable abbrev σ : Measure S2 :=
  (volume : Measure (Space 3)).toSphere

/-- The surface area of the unit 2-sphere is `4π`. -/
theorem σ_univ : σ Set.univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [Measure.toSphere_apply_univ, Space.finrank_eq_dim, Space.volume_metricBall_three]
  rw [← ENNReal.ofReal_natCast 3, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- The evaluation of a complex polynomial in `(x, y, z)` at points of `Space 3` is continuous. -/
lemma continuous_eval_space (p : Poly3) :
    Continuous (fun x : Space 3 => MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simpa only [eval_C] using continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    refine hp.mul (Complex.continuous_ofReal.comp ?_)
    have hcoord : (fun x : Space 3 => x i) = fun x => Space.basis.repr x i :=
      funext fun x => (Space.basis_repr_apply x i).symm
    rw [hcoord]
    exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp Space.basis.repr.continuous

/-- Restriction of complex polynomials in `(x, y, z)` to continuous functions on `S2`. -/
noncomputable def sphRestrict : Poly3 →ₗ[ℂ] C(S2, ℂ) where
  toFun p :=
    ⟨fun ω : S2 => MvPolynomial.eval (fun i => ((ω.1 i : ℝ) : ℂ)) p,
      (continuous_eval_space p).comp continuous_subtype_val⟩
  map_add' p q := by
    ext ω
    simp [map_add]
  map_smul' c p := by
    ext ω
    simp [smul_eq_C_mul]

/-- Pointwise evaluation formula for `sphRestrict`. -/
theorem sphRestrict_apply (p : Poly3) (ω : S2) :
    sphRestrict p ω = MvPolynomial.eval (fun i => ((ω.1 i : ℝ) : ℂ)) p := rfl

lemma sphRestrict_one : sphRestrict 1 = 1 := by
  ext ω; simp [sphRestrict_apply]

lemma sphRestrict_C (c : ℂ) : sphRestrict (C c) = ContinuousMap.const S2 c := by
  ext ω; simp [sphRestrict_apply]

lemma sphRestrict_mul (p q : Poly3) : sphRestrict (p * q) = sphRestrict p * sphRestrict q := by
  ext ω; simp [sphRestrict_apply]

lemma sphRestrict_pow (p : Poly3) (n : ℕ) : sphRestrict (p ^ n) = (sphRestrict p) ^ n := by
  ext ω; simp [sphRestrict_apply]

/-- The complex subspace of degree-`l` spherical harmonics in `C(S2, ℂ)`. -/
noncomputable def sphericalHarmonics (l : ℕ) : Submodule ℂ C(S2, ℂ) :=
  (harmonic l).map sphRestrict

/-- Scaling identity for evaluation of a homogeneous polynomial on `Space 3`. -/
lemma eval_space_smul_of_isHomogeneous {l : ℕ} {p : Poly3} (hp : p.IsHomogeneous l)
    (r : ℝ) (x : Space 3) :
    MvPolynomial.eval (fun i => (((r • x) i : ℝ) : ℂ)) p =
      (r : ℂ) ^ l * MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p := by
  have hcoord : (fun i : Fin 3 => (((r • x) i : ℝ) : ℂ)) =
      (r : ℂ) • (fun i : Fin 3 => ((x i : ℝ) : ℂ)) := by
    funext i
    simp [Pi.smul_apply, smul_eq_mul]
  rw [hcoord]
  simpa [smul_eq_mul] using hp.eval_smul (r : ℂ) (fun i => ((x i : ℝ) : ℂ))

/-- A complex polynomial in 3 variables that vanishes on `Space 3` is zero. -/
private lemma eq_zero_of_eval_space_eq_zero {p : Poly3}
    (h : ∀ x : Space 3, MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p = 0) : p = 0 := by
  refine MvPolynomial.funext_set (p := p) (q := 0) (fun _ => Set.range ((↑) : ℝ → ℂ))
    (fun _ => Set.infinite_range_of_injective ofReal_injective) fun y hy => ?_
  choose r hr using fun i => hy i (Set.mem_univ i)
  have hy' : y = fun i => (((⟨r⟩ : Space 3) i : ℝ) : ℂ) := funext fun i => (hr i).symm
  rw [map_zero, hy']
  exact h ⟨r⟩

/-- **`sphRestrict` is injective on homogeneous polynomials of degree `l`.** -/
theorem sphRestrict_injOn_homogeneous (l : ℕ) :
    Set.InjOn sphRestrict (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ l : Set Poly3) := by
  intro p hp q hq hpq
  have hsub : (p - q) ∈ MvPolynomial.homogeneousSubmodule (Fin 3) ℂ l :=
    Submodule.sub_mem _ hp hq
  rw [mem_homogeneousSubmodule] at hsub
  have hS2 : ∀ ω : S2, MvPolynomial.eval (fun i => ((ω.1 i : ℝ) : ℂ)) (p - q) = 0 := by
    intro ω
    have h1 := congrArg (fun f : C(S2, ℂ) => f ω) hpq
    simp only [sphRestrict_apply] at h1
    rw [map_sub, h1, sub_self]
  have hR3 : ∀ x : Space 3, MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) (p - q) = 0 := by
    intro x
    by_cases hx : x = 0
    · subst hx
      rcases l with _ | k
      · let ω₀ : S2 := ⟨Space.basis 0, by simp⟩
        have h0 := eval_space_smul_of_isHomogeneous hsub 0 ω₀.1
        simp only [zero_smul, Complex.ofReal_zero, pow_zero, one_mul] at h0
        rw [h0, hS2 ω₀]
      · have h0 := eval_space_smul_of_isHomogeneous hsub 0 (0 : Space 3)
        simp only [zero_smul, Complex.ofReal_zero, zero_pow (Nat.succ_ne_zero k), zero_mul] at h0
        exact h0
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let ω : S2 := ⟨‖x‖⁻¹ • x, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnx),
          inv_mul_cancel₀ hnx.ne']⟩
      have hx_eq : ‖x‖ • ω.1 = x := by
        simp only [ω, smul_smul, mul_inv_cancel₀ hnx.ne', one_smul]
      rw [← hx_eq, eval_space_smul_of_isHomogeneous hsub ‖x‖ ω.1, hS2 ω, mul_zero]
  exact sub_eq_zero.mp (eq_zero_of_eval_space_eq_zero hR3)

/-- **The space of spherical harmonics of degree `l` has complex dimension `2l + 1`.** -/
theorem finrank_sphericalHarmonics (l : ℕ) :
    Module.finrank ℂ (sphericalHarmonics l) = 2 * l + 1 := by
  have hinj : Function.Injective (sphRestrict.domRestrict (harmonic l)) := by
    intro p q hpq
    apply Subtype.ext
    exact sphRestrict_injOn_homogeneous l p.2.1 q.2.1 hpq
  have hrange : LinearMap.range (sphRestrict.domRestrict (harmonic l)) = sphericalHarmonics l := by
    ext f
    simp [sphericalHarmonics, Submodule.mem_map]
  have heq : harmonic l ≃ₗ[ℂ] sphericalHarmonics l :=
    (LinearEquiv.ofInjective _ hinj).trans (LinearEquiv.ofEq _ _ hrange)
  rw [← heq.finrank_eq, finrank_harmonic]

/-- Transport of integrals on `S2` (in `Space 3`) to the unit sphere of `EuclideanSpace ℝ (Fin 3)`
via `Space.basis.repr`. -/
lemma integral_toSphere_space_eq_euclidean {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → F) :
    ∫ ω : S2, f ⟨Space.basis.repr ω.1, by simp⟩ ∂σ =
      ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, f ω
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
  let T : Space 3 ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) := Space.basis.repr
  let e : S2 ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    { toFun := fun ω => ⟨T ω.1, by simp⟩
      invFun := fun ω => ⟨T.symm ω.1, by simp⟩
      left_inv := fun ω => Subtype.ext (by simp)
      right_inv := fun ω => Subtype.ext (by simp)
      continuous_toFun := (T.continuous.comp continuous_subtype_val).subtype_mk (fun _ => by simp)
      continuous_invFun :=
        (T.symm.continuous.comp continuous_subtype_val).subtype_mk (fun _ => by simp) }
  have hmp : MeasurePreserving e.toMeasurableEquiv σ
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by
    refine ⟨e.toMeasurableEquiv.measurable, ?_⟩
    ext s hs
    have hm : Measurable (e : S2 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      e.continuous.measurable
    change Measure.map (e : S2 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) σ s = _
    rw [Measure.map_apply hm hs, Measure.toSphere_apply' _ (hm hs), Measure.toSphere_apply' _ hs,
      Space.finrank_eq_dim, finrank_euclideanSpace_fin]
    congr 1
    have himg : (Subtype.val '' (e ⁻¹' s) : Set (Space 3)) =
        T.symm '' (Subtype.val '' s) := by
      ext x
      constructor
      · rintro ⟨ω, hω, rfl⟩
        exact ⟨T ω.1, ⟨e ω, hω, rfl⟩, by simp⟩
      · rintro ⟨y, ⟨ω, hω, rfl⟩, rfl⟩
        refine ⟨⟨T.symm ω.1, by simp⟩, ?_, rfl⟩
        simpa [e] using hω
    rw [himg]
    have hsmul : Set.Ioo (0 : ℝ) 1 • (T.symm '' (Subtype.val '' s)) =
        T.symm '' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
      rw [← Set.image2_smul, ← Set.image2_smul, Set.image_image2_right_comm]
      intro a b; exact (T.symm.map_smul a b).symm
    have hpre : T.symm '' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) =
        T ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩; simpa using hy
      · intro hx; exact ⟨T x, hx, by simp⟩
    rw [hsmul, hpre]
    have hT : MeasurePreserving T (volume : Measure (Space 3))
        (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
      T.measurePreserving
    exact (hT.measure_preimage_emb T.toHomeomorph.measurableEmbedding _).trans rfl
  exact hmp.integral_comp' f

end QM.AngularMomentum.SphericalHarmonics
