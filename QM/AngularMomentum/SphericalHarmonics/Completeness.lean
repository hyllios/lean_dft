/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Algebra.MvPolynomial.Fischer
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import QM.AngularMomentum.SphericalHarmonics.Explicit

/-!
# Completeness of the spherical harmonics in `L²(S², σ)`

Stage D of spherical harmonics (A4++). We combine the Fischer decomposition
`P_{n+2} = H_{n+2} ⊕ r² P_n` (`MvPolynomial.fischer_sup`) with the complex Stone–Weierstrass
theorem on the compact unit 2-sphere `S2` and density of `C(S2, ℂ)` in `L²(S², σ)` to construct the
Hilbert basis `Ylm_hilbertBasis : HilbertBasis YlmIdx ℂ SphereL2` (Axler–Bourdon–Ramey, Thm. 5.12).

## Main definitions

* `QM.AngularMomentum.SphericalHarmonics.YlmIdx`:
  index type `Σ l : ℕ, { m : ℤ // |m| ≤ (l : ℤ) }`.
* `QM.AngularMomentum.SphericalHarmonics.SphereL2`: `MeasureTheory.Lp ℂ 2 σ`.
* `QM.AngularMomentum.SphericalHarmonics.toSphereL2`:
  continuous embedding `C(S2, ℂ) →L[ℂ] SphereL2`.
* `QM.AngularMomentum.SphericalHarmonics.YlmL2`: the spherical harmonic `Y_l^m` in `SphereL2`.
* `QM.AngularMomentum.SphericalHarmonics.Ylm_hilbertBasis`: Hilbert basis of `SphereL2`.

## Main results

* `QM.AngularMomentum.SphericalHarmonics.toSphereL2_ae`: `(toSphereL2 f : S2 → ℂ) =ᵐ[σ] f`.
* `QM.AngularMomentum.SphericalHarmonics.Ylm_hilbertBasis_apply`: `Ylm_hilbertBasis i = YlmL2 i`.
-/

namespace QM.AngularMomentum.SphericalHarmonics

open MeasureTheory MvPolynomial Complex Module
open scoped InnerProductSpace

/-- Index type for the spherical harmonics `{ (l, m) : l ∈ ℕ, |m| ≤ l }`. -/
abbrev YlmIdx := Σ l : ℕ, { m : ℤ // |m| ≤ (l : ℤ) }

/-- The angular Hilbert space `L²(S², σ)`. -/
noncomputable abbrev SphereL2 := MeasureTheory.Lp ℂ 2 σ

private instance instCompactSpaceS2 : CompactSpace S2 :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space 3) 1)

/-- Continuous embedding of `C(S2, ℂ)` into `SphereL2 = Lp ℂ 2 σ`. -/
noncomputable def toSphereL2 : C(S2, ℂ) →L[ℂ] SphereL2 :=
  ContinuousMap.toLp 2 σ ℂ

/-- `toSphereL2 f` agrees with `f` almost everywhere with respect to `σ`. -/
theorem toSphereL2_ae (f : C(S2, ℂ)) : (toSphereL2 f : S2 → ℂ) =ᵐ[σ] f :=
  ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) σ f

/-- The spherical harmonic `Y_l^m` viewed in `SphereL2`. -/
noncomputable def YlmL2 (i : YlmIdx) : SphereL2 :=
  toSphereL2 (sphRestrict (Ylm i.1 i.2.1))

/-! ### Orthonormality of `YlmL2` in `SphereL2` -/

lemma inner_toSphereL2 (f g : C(S2, ℂ)) :
    ⟪toSphereL2 f, toSphereL2 g⟫_ℂ =
      ∫ ω : S2, starRingEnd ℂ (f ω) * g ω ∂σ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [toSphereL2_ae f, toSphereL2_ae g] with ω hf hg
  rw [hf, hg, RCLike.inner_apply']

/-- `{ YlmL2 i }` is an orthonormal family in `SphereL2`. -/
theorem orthonormal_YlmL2 : Orthonormal ℂ YlmL2 := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [YlmL2, YlmL2, inner_toSphereL2, Ylm_orthonormal i.2.2 j.2.2]
  have heq : (i = j) ↔ (i.1 = j.1 ∧ i.2.1 = j.2.1) := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rcases i with ⟨l₁, ⟨m₁, hm₁⟩⟩
      rcases j with ⟨l₂, ⟨m₂, hm₂⟩⟩
      rintro ⟨rfl, rfl⟩
      rfl
  simp [heq]

/-! ### Algebraic span via the Fischer decomposition -/

/-- For each degree `l`, `{ Ylm l m | |m| ≤ l }` spans `harmonic l`. -/
private lemma harmonic_le_span_Ylm (l : ℕ) :
    harmonic l ≤ Submodule.span ℂ (Set.range fun m : { m : ℤ // |m| ≤ (l : ℤ) } => Ylm l m.1) := by
  let e : { m : ℤ // |m| ≤ (l : ℤ) } ≃ Fin (2 * l + 1) :=
    { toFun := fun m => ⟨(m.1 + l).toNat, by have := abs_le.mp m.2; omega⟩
      invFun := fun k => ⟨(k.1 : ℤ) - l, abs_le.mpr ⟨by omega, by omega⟩⟩
      left_inv := fun m => Subtype.ext (by have := abs_le.mp m.2; dsimp; omega)
      right_inv := fun k => Fin.ext (by dsimp; omega) }
  let : Fintype { m : ℤ // |m| ≤ (l : ℤ) } := Fintype.ofEquiv (Fin (2 * l + 1)) e.symm
  let v : { m : ℤ // |m| ≤ (l : ℤ) } → harmonic l :=
    fun m => ⟨Ylm l m.1, Ylm_mem_harmonic l m.1⟩
  have hli : LinearIndependent ℂ v := by
    refine Fintype.linearIndependent_iff.mpr fun c hc m => ?_
    have h0 : ∑ k : { m : ℤ // |m| ≤ (l : ℤ) }, c k • YlmL2 ⟨l, k⟩ = 0 := by
      have hpoly : ∑ k : { m : ℤ // |m| ≤ (l : ℤ) }, c k • Ylm l k.1 = 0 := by
        simpa [v] using congrArg Subtype.val hc
      have h1 := congrArg (fun p => toSphereL2 (sphRestrict p)) hpoly
      simpa only [map_sum, map_smul, map_zero, YlmL2] using h1
    have hinner := congrArg (fun x : SphereL2 => ⟪YlmL2 ⟨l, m⟩, x⟫_ℂ) h0
    simp only [inner_zero_right, inner_sum, inner_smul_right] at hinner
    have hon : ∀ k : { m : ℤ // |m| ≤ (l : ℤ) },
        ⟪YlmL2 ⟨l, m⟩, YlmL2 ⟨l, k⟩⟫_ℂ = if m = k then 1 else 0 := fun k => by
      have h := orthonormal_iff_ite.mp orthonormal_YlmL2 ⟨l, m⟩ ⟨l, k⟩
      simpa using h
    simp only [hon, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      at hinner
    exact hinner
  have hcard : Fintype.card { m : ℤ // |m| ≤ (l : ℤ) } = 2 * l + 1 := by
    rw [Fintype.card_congr e, Fintype.card_fin]
  have htop : Submodule.span ℂ (Set.range v) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hli, hcard, finrank_harmonic]
  intro p hp
  have hmem : (⟨p, hp⟩ : harmonic l) ∈ Submodule.span ℂ (Set.range v) := by
    rw [htop]; trivial
  have hmap := Submodule.apply_mem_span_image_of_mem_span (harmonic l).subtype hmem
  have himg : (harmonic l).subtype '' Set.range v =
      Set.range (fun m : { m : ℤ // |m| ≤ (l : ℤ) } => Ylm l m.1) := by
    ext q
    simp only [Set.mem_image, Set.mem_range, Submodule.coe_subtype, v]
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
      exact ⟨m, rfl⟩
    · rintro ⟨m, rfl⟩
      exact ⟨⟨Ylm l m.1, Ylm_mem_harmonic l m.1⟩, ⟨m, rfl⟩, rfl⟩
  rwa [himg] at hmap

/-- On the unit sphere `S2`, `r² = x² + y² + z²` restricts to the constant function `1`. -/
private lemma sphRestrict_rSq : sphRestrict (MvPolynomial.rSq (Fin 3) ℂ) = 1 := by
  ext ω
  rw [sphRestrict_apply, MvPolynomial.rSq, map_sum, Fin.sum_univ_three]
  simp only [map_pow, eval_X, ContinuousMap.one_apply]
  have hnorm : ‖ω.1‖ ^ 2 = 1 := by
    rw [mem_sphere_zero_iff_norm.mp ω.2, one_pow]
  have hsum : (ω.1 0) ^ 2 + (ω.1 1) ^ 2 + (ω.1 2) ^ 2 = 1 := by
    rw [← Space.basis.repr.norm_map, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hnorm
    simpa only [Space.basis_repr_apply, Real.norm_eq_abs, sq_abs] using hnorm
  exact_mod_cast hsum

/-- Every homogeneous polynomial of degree `0` or `1` is harmonic. -/
private lemma homogeneous_le_harmonic_of_le_one {d : ℕ} (hd : d ≤ 1) :
    MvPolynomial.homogeneousSubmodule (Fin 3) ℂ d ≤ harmonic d := by
  intro p hp
  refine mem_harmonicSubmodule.mpr ⟨(mem_homogeneousSubmodule d p).mp hp, ?_⟩
  rw [laplacian_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hdeg : p.totalDegree ≤ 1 := ((mem_homogeneousSubmodule d p).mp hp).totalDegree_le.trans hd
  ext m
  rw [coeff_pderiv_pderiv]
  have hgt : 1 < (m + Finsupp.single i 2).sum fun _ e => e := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl]
    omega
  have hc0 : p.coeff (m + Finsupp.single i 2) = 0 := by
    by_contra hne
    have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
    omega
  simp [hc0]

/-- By the Fischer decomposition, the restriction of every polynomial `p : Poly3` to `S2` lies in
the linear span of `{ sphRestrict (Ylm l m) }`. -/
private lemma sphRestrict_mem_span_Ylm (p : Poly3) :
    sphRestrict p ∈
      Submodule.span ℂ (Set.range fun i : YlmIdx => sphRestrict (Ylm i.1 i.2.1)) := by
  set S : Submodule ℂ C(S2, ℂ) :=
    Submodule.span ℂ (Set.range fun i : YlmIdx => sphRestrict (Ylm i.1 i.2.1))
  have hharm : ∀ l : ℕ, ∀ h ∈ harmonic l, sphRestrict h ∈ S := by
    intro l h hh
    have hm := harmonic_le_span_Ylm l hh
    have hmap := Submodule.apply_mem_span_image_of_mem_span sphRestrict hm
    refine Submodule.span_mono ?_ hmap
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    exact ⟨⟨l, m⟩, rfl⟩
  have hhom : ∀ d : ℕ, ∀ q ∈ MvPolynomial.homogeneousSubmodule (Fin 3) ℂ d, sphRestrict q ∈ S := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro q hq
      rcases lt_or_ge d 2 with hd | hd
      · exact hharm d q (homogeneous_le_harmonic_of_le_one (by omega) hq)
      · obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
        rw [← MvPolynomial.fischer_sup n] at hq
        obtain ⟨h, hh, r, hr, rfl⟩ := Submodule.mem_sup.mp hq
        obtain ⟨q', hq', rfl⟩ := Submodule.mem_map.mp hr
        simp only [LinearMap.mulLeft_apply, map_add, sphRestrict_mul, sphRestrict_rSq, one_mul]
        exact S.add_mem (hharm (n + 2) h hh) (ih n (by omega) q' hq')
  -- Decompose an arbitrary polynomial into its homogeneous components.
  rw [← MvPolynomial.sum_homogeneousComponent p]
  rw [map_sum]
  refine S.sum_mem fun d _ => ?_
  exact hhom d _ ((mem_homogeneousSubmodule d _).mpr (p.homogeneousComponent_isHomogeneous d))

/-! ### Complex Stone–Weierstrass on `S2` and density in `SphereL2` -/

/-- The `StarSubalgebra` of polynomial restrictions in `C(S2, ℂ)`. -/
private noncomputable def polyStarSubalgebra : StarSubalgebra ℂ C(S2, ℂ) where
  carrier := Set.range sphRestrict
  mul_mem' := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨p * q, sphRestrict_mul p q⟩
  one_mem' := ⟨1, sphRestrict_one⟩
  add_mem' := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨p + q, map_add sphRestrict p q⟩
  zero_mem' := ⟨0, map_zero sphRestrict⟩
  algebraMap_mem' c := ⟨C c, by ext ω; simp [sphRestrict_apply]⟩
  star_mem' := by
    rintro _ ⟨p, rfl⟩
    refine ⟨MvPolynomial.map (starRingEnd ℂ) p, ?_⟩
    ext ω
    simp only [sphRestrict_apply, ContinuousMap.star_apply, star_def, MvPolynomial.eval_map]
    have hev : MvPolynomial.eval₂ (starRingEnd ℂ) (fun i => ((ω.1 i : ℝ) : ℂ)) p =
        starRingEnd ℂ (MvPolynomial.eval (fun i => ((ω.1 i : ℝ) : ℂ)) p) := by
      induction p using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp => simp [hp]
    exact hev

/-- Polynomial restrictions separate points of `S2`. -/
private lemma polyStarSubalgebra_separatesPoints : polyStarSubalgebra.SeparatesPoints := by
  intro ω₁ ω₂ hne
  have hval : ω₁.1 ≠ ω₂.1 := fun h => hne (Subtype.ext h)
  have hex : ∃ i : Fin 3, ω₁.1 i ≠ ω₂.1 i := by
    by_contra hall
    push Not at hall
    exact hval (Space.eq_of_apply hall)
  obtain ⟨i, hi⟩ := hex
  refine ⟨⇑(sphRestrict (X i)), ⟨sphRestrict (X i), ⟨X i, rfl⟩, rfl⟩, ?_⟩
  simp only [sphRestrict_apply, eval_X]
  exact_mod_cast hi

/-- The linear span of `{ YlmL2 i }` is dense in `SphereL2`. -/
private theorem dense_span_YlmL2 :
    ⊤ ≤ (Submodule.span ℂ (Set.range YlmL2)).topologicalClosure := by
  -- Step 1: `polyStarSubalgebra` is dense in `C(S2, ℂ)` by complex Stone–Weierstrass.
  have hSW : polyStarSubalgebra.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
      polyStarSubalgebra polyStarSubalgebra_separatesPoints
  have hdense_C : Dense (Submodule.span ℂ
      (Set.range fun i : YlmIdx => sphRestrict (Ylm i.1 i.2.1)) : Set C(S2, ℂ)) := by
    have hpoly_dense : Dense (polyStarSubalgebra : Set C(S2, ℂ)) := by
      intro f
      have hf : f ∈ polyStarSubalgebra.topologicalClosure := by rw [hSW]; trivial
      exact hf
    refine hpoly_dense.mono ?_
    rintro _ ⟨p, rfl⟩
    exact sphRestrict_mem_span_Ylm p
  -- Step 2: `toSphereL2` has dense range in `SphereL2`.
  have hdense_toL2 : DenseRange toSphereL2 :=
    ContinuousMap.toLp_denseRange ℂ σ ℂ (by norm_num)
  -- Step 3: image of a dense subset under `toSphereL2` is dense in `SphereL2`.
  have hdense_img : Dense (toSphereL2 ''
      (Submodule.span ℂ
        (Set.range fun i : YlmIdx => sphRestrict (Ylm i.1 i.2.1)) : Set C(S2, ℂ))) :=
    hdense_toL2.dense_image toSphereL2.continuous hdense_C
  have himg_eq : toSphereL2 ''
      (Submodule.span ℂ
        (Set.range fun i : YlmIdx => sphRestrict (Ylm i.1 i.2.1)) : Set C(S2, ℂ)) =
      (Submodule.span ℂ (Set.range YlmL2) : Set SphereL2) := by
    have h1 := Submodule.map_span toSphereL2.toLinearMap
      (Set.range fun i : YlmIdx => sphRestrict (Ylm i.1 i.2.1))
    have h2 : toSphereL2.toLinearMap ''
        Set.range (fun i : YlmIdx => sphRestrict (Ylm i.1 i.2.1)) = Set.range YlmL2 := by
      ext x
      simp [YlmL2]
    rw [h2] at h1
    exact congrArg SetLike.coe h1
  rw [himg_eq] at hdense_img
  intro x _
  exact hdense_img x

/-- **Completeness of spherical harmonics** (Axler–Bourdon–Ramey, Thm. 5.12):
`{ Y_{l,m} }` forms a `HilbertBasis` of `SphereL2 = L²(S², σ)`. -/
noncomputable def Ylm_hilbertBasis : HilbertBasis YlmIdx ℂ SphereL2 :=
  HilbertBasis.mk orthonormal_YlmL2 dense_span_YlmL2

/-- The `i`-th basis vector of `Ylm_hilbertBasis` is `YlmL2 i`. -/
theorem Ylm_hilbertBasis_apply (i : YlmIdx) : Ylm_hilbertBasis i = YlmL2 i :=
  congrFun (HilbertBasis.coe_mk orthonormal_YlmL2 dense_span_YlmL2) i

end QM.AngularMomentum.SphericalHarmonics
