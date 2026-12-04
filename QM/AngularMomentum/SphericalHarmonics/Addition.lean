/-
Copyright (c) 2026 Miguel A. L. Marques. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miguel A. L. Marques
-/
import ForMathlib.Algebra.MvPolynomial.OrthogonalSubstitution
import ForMathlib.Analysis.SphericalAverage
import Mathlib.Algebra.MvPolynomial.Monad
import QM.AngularMomentum.SphericalHarmonics.Completeness

/-!
# Addition theorem for spherical harmonics

The finite sum over magnetic quantum numbers is the reproducing kernel of the degree-`l`
harmonic subspace. Orthogonal changes of variables preserve this subspace and surface measure,
so we can evaluate the kernel with one argument at the north pole. There only order zero survives.

## Main results

* `QM.AngularMomentum.SphericalHarmonics.Ylm_addition`: the two-point sum equals
  `(2l+1)/(4π)` times the Legendre polynomial at the inner product of the directions
  (NIST DLMF, Eq. 14.30.9).
-/

namespace QM.AngularMomentum.SphericalHarmonics

open MeasureTheory Complex MvPolynomial ForMathlib
open scoped InnerProductSpace ComplexConjugate

private noncomputable abbrev north := sphPoint 0 0

private lemma exists_sphPoint (u : S2) :
    ∃ θ φ, 0 ≤ θ ∧ θ ≤ Real.pi ∧ sphPoint θ φ = u := by
  let z : ℂ := ⟨u.1 0, u.1 1⟩
  have normsq : (u.1 0) ^ 2 + (u.1 1) ^ 2 + (u.1 2) ^ 2 = 1 := by
    have h := real_inner_self_eq_norm_sq u.1
    rw [Space.inner_eq_sum, Fin.sum_univ_three, mem_sphere_zero_iff_norm.mp u.2] at h
    nlinarith
  have hc : Real.cos (Real.arccos (u.1 2)) = u.1 2 :=
    Real.cos_arccos (by nlinarith [sq_nonneg (u.1 0), sq_nonneg (u.1 1)])
      (by nlinarith [sq_nonneg (u.1 0), sq_nonneg (u.1 1)])
  have hs : Real.sin (Real.arccos (u.1 2)) = ‖z‖ := by
    rw [Real.sin_arccos, ← Real.sqrt_sq (norm_nonneg z)]
    congr 1
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp [z]
    nlinarith
  refine ⟨Real.arccos (u.1 2), z.arg, Real.arccos_nonneg _, Real.arccos_le_pi _, Subtype.ext ?_⟩
  ext i
  fin_cases i
  · change (sphPoint _ _).1 0 = u.1 0
    rw [sphPoint_apply_zero, hs]
    exact norm_mul_cos_arg z
  · change (sphPoint _ _).1 1 = u.1 1
    rw [sphPoint_apply_one, hs]
    exact norm_mul_sin_arg z
  · exact hc

private lemma Ylm_north_of_ne {l : ℕ} {m : ℤ} (hm : |m| ≤ (l : ℤ)) (hn : m ≠ 0) :
    sphRestrict (Ylm l m) north = 0 := by
  have hk : m.natAbs ≠ 0 := by omega
  rw [Ylm_spherical l m hm 0 0 le_rfl Real.pi_pos.le]
  simp [ForMathlib.assocLegendre, hk]

private lemma Ylm_zero_eval (l : ℕ) (u : S2) :
    sphRestrict (Ylm l 0) u =
      ((Real.sqrt ((2 * (l : ℝ) + 1) / (4 * Real.pi)) *
        ForMathlib.assocLegendre l 0 (u.1 2) : ℝ) : ℂ) := by
  obtain ⟨θ, φ, h0, hπ, rfl⟩ := exists_sphPoint u
  rw [Ylm_spherical l 0 (by simp) θ φ h0 hπ]
  simp [sphPoint_apply_two, Nat.factorial_ne_zero]

private lemma kernel_at_north (l : ℕ) (u : S2) :
    (∑ m ∈ Finset.Icc (-(l : ℤ)) l,
      conj (sphRestrict (Ylm l m) north) * sphRestrict (Ylm l m) u) =
      ((((2 * (l : ℝ) + 1) / (4 * Real.pi)) * ForMathlib.assocLegendre l 0 (u.1 2) : ℝ) : ℂ) := by
  rw [Finset.sum_eq_single 0]
  · rw [Ylm_zero_eval, Ylm_zero_eval]
    simp only [north, sphPoint_apply_two, Real.cos_zero, ForMathlib.assocLegendre_zero_one,
      mul_one, conj_ofReal, ← ofReal_mul]
    congr 1
    rw [← mul_assoc, Real.mul_self_sqrt (by positivity)]
  · intro m hm hn
    simp [Ylm_north_of_ne (abs_le.mpr (Finset.mem_Icc.mp hm)) hn]
  · simp

private lemma rotate_harmonic (T : Space 3 ≃ₗᵢ[ℝ] Space 3) {l : ℕ} (p : Poly3)
    (hp : p ∈ harmonic l) :
    ∃ q ∈ harmonic l, ∀ w, sphRestrict q w = sphRestrict p (sphereMap T w) := by
  let A (i j : Fin 3) : ℂ := (T.symm (Space.basis i)) j
  have gram (i k : Fin 3) : ∑ j, A i j * A k j = if i = k then 1 else 0 := by
    have h := T.symm.inner_map_map (Space.basis i) (Space.basis k)
    rw [Space.inner_eq_sum] at h
    simpa [A, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Space.basis_apply, apply_ite] using
      congrArg Complex.ofReal h
  refine ⟨linearSubst A p, linearSubst_mem_harmonicSubmodule A gram hp, fun w => ?_⟩
  have row (i : Fin 3) :
      ∑ j, A i j * (w.1 j : ℂ) = ((T w.1) i : ℂ) := by
    have h := T.inner_map_map (T.symm (Space.basis i)) w.1
    rw [T.apply_symm_apply, Space.basis_inner, Space.inner_eq_sum] at h
    simpa [A, ← Complex.ofReal_mul, ← Complex.ofReal_sum] using congrArg Complex.ofReal h.symm
  simp only [sphRestrict_apply, linearSubst, ForMathlib.coe_sphereMap]
  change eval₂Hom (RingHom.id ℂ) _ (bind₁ _ p) = _
  rw [eval₂Hom_bind₁]
  simp [row]

private noncomputable def kernelPoly (l : ℕ) (v : S2) : Poly3 :=
  ∑ m ∈ Finset.Icc (-(l : ℤ)) l, conj (sphRestrict (Ylm l m) v) • Ylm l m

private lemma kernel_mem (l : ℕ) (v : S2) : kernelPoly l v ∈ harmonic l :=
  Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Ylm_mem_harmonic l m)

private lemma kernel_conj (l : ℕ) (u v : S2) :
    conj (sphRestrict (kernelPoly l u) v) = sphRestrict (kernelPoly l v) u := by
  simp [kernelPoly, map_sum, ContinuousMap.sum_apply, mul_comm]

private lemma kernel_reproduces (l : ℕ) (u : S2) {p : Poly3} (hp : p ∈ harmonic l) :
    ⟪toSphereL2 (sphRestrict (kernelPoly l u)), toSphereL2 (sphRestrict p)⟫_ℂ =
      sphRestrict p u := by
  have hmem := harmonic_le_span_Ylm l hp
  clear hp
  induction hmem using Submodule.span_induction with
  | mem q h =>
    obtain ⟨⟨m, hm⟩, rfl⟩ := h
    have hm' : m ∈ Finset.Icc (-(l : ℤ)) l := Finset.mem_Icc.mpr (abs_le.mp hm)
    simp only [kernelPoly, map_sum, map_smul, sum_inner, inner_smul_left, starRingEnd_self_apply]
    rw [Finset.sum_eq_single m]
    · rw [inner_toSphereL2, Ylm_orthonormal hm hm]
      simp
    · intro k hk hkm
      simp [inner_toSphereL2, Ylm_orthonormal (abs_le.mpr (Finset.mem_Icc.mp hk)) hm, hkm]
    · simp [hm']
  | zero => simp
  | add x y _ _ hx hy => simp [inner_add_right, hx, hy]
  | smul a x _ hx => simp [inner_smul_right, hx]

private lemma kernel_reproduces_integral (l : ℕ) (u : S2) {p : Poly3} (hp : p ∈ harmonic l) :
    (∫ w : S2, conj (sphRestrict (kernelPoly l u) w) * sphRestrict p w ∂σ) = sphRestrict p u := by
  rw [← inner_toSphereL2]
  exact kernel_reproduces l u hp

private lemma kernel_invariant (l : ℕ) (T : Space 3 ≃ₗᵢ[ℝ] Space 3) (u v : S2) :
    sphRestrict (kernelPoly l (sphereMap T v)) (sphereMap T u) =
      sphRestrict (kernelPoly l v) u := by
  obtain ⟨p, hp, ep⟩ := rotate_harmonic T (kernelPoly l (sphereMap T v)) (kernel_mem ..)
  obtain ⟨q, hq, eq⟩ := rotate_harmonic T.symm (kernelPoly l u) (kernel_mem ..)
  have mp : MeasurePreserving (sphereHomeomorph T).toMeasurableEquiv σ σ :=
    ⟨(sphereHomeomorph T).toMeasurableEquiv.measurable, toSphere_map_sphereMap T⟩
  have move := mp.integral_comp' (fun w : S2 =>
    conj (sphRestrict q w) * sphRestrict (kernelPoly l (sphereMap T v)) w)
  change (∫ w, conj (sphRestrict q (sphereMap T w)) *
    sphRestrict (kernelPoly l (sphereMap T v)) (sphereMap T w) ∂σ) = _ at move
  have inv (w : S2) : sphereMap T.symm (sphereMap T w) = w := Subtype.ext (T.symm_apply_apply _)
  have eqT (w : S2) : sphRestrict q (sphereMap T w) = sphRestrict (kernelPoly l u) w := by
    rw [eq, inv]
  simp_rw [eqT, ← ep] at move
  rw [kernel_reproduces_integral l u hp, ep] at move
  calc
    _ = ∫ w : S2, conj (sphRestrict q w) * sphRestrict (kernelPoly l (sphereMap T v)) w ∂σ := move
    _ = conj (sphRestrict q (sphereMap T v)) := by
      rw [← kernel_reproduces_integral l (sphereMap T v) hq, ← integral_conj]
      simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
    _ = _ := by rw [eqT, kernel_conj]

/-- The addition theorem for the normalized spherical harmonics with surface area `4π`.
The degree-`l` sum depends only on the inner product of the two unit directions. -/
theorem Ylm_addition (l : ℕ) (u v : S2) :
    ∑ m ∈ Finset.Icc (-(l : ℤ)) l,
        sphRestrict (Ylm l m) u * conj (sphRestrict (Ylm l m) v) =
      ((((2 * (l : ℝ) + 1) / (4 * Real.pi)) *
        ForMathlib.assocLegendre l 0 (inner ℝ u.1 v.1) : ℝ) : ℂ) := by
  let T := (ℝ ∙ (v.1 - north.1))ᗮ.reflection
  have hv : sphereMap T v = north :=
    Subtype.ext (Submodule.reflection_sub ((mem_sphere_zero_iff_norm.mp v.2).trans
      (mem_sphere_zero_iff_norm.mp north.2).symm))
  have hn : north.1 = Space.basis (2 : Fin 3) := by
    ext i
    fin_cases i <;> simp [north, sphPoint, Space.basis_apply]
  have dot := T.inner_map_map u.1 v.1
  have pole : T v.1 = Space.basis 2 := (congrArg Subtype.val hv).trans hn
  rw [pole, Space.inner_basis] at dot
  calc
    _ = sphRestrict (kernelPoly l v) u := by simp [kernelPoly, ContinuousMap.sum_apply, mul_comm]
    _ = sphRestrict (kernelPoly l (sphereMap T v)) (sphereMap T u) := (kernel_invariant ..).symm
    _ = _ := by
      rw [hv, ← dot]
      simpa [kernelPoly, ContinuousMap.sum_apply] using kernel_at_north l (sphereMap T u)

end QM.AngularMomentum.SphericalHarmonics
