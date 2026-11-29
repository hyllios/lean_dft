/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# Square-summable coefficient sequences are `L²` functions on the torus

Mathlib's `UnitAddTorus.mFourierBasis` is a Hilbert basis of `L²(UnitAddTorus d)` indexed by
`d → ℤ`, for the normalized Haar measure (Lebesgue measure on the unit box), with coefficients
`mFourierCoeff f n = ∫ exp(-2πi n·t) f(t) dt`. This file packages it as a correspondence between
square-summable coefficient sequences `c : (d → ℤ) → ℂ` and `L²` functions, with Parseval's
identity.

The measure is named explicitly (`torusMeasure d`), because Mathlib defines the normalized measure
on the circle only as a local instance in `AddCircleMulti`.

## Main definitions and results

* `ForMathlib.torusMeasure`, `ForMathlib.TorusL2`: the normalized measure and `L²` of the torus.
* `ForMathlib.ofCoeff`: the `L²` function with a given square-summable coefficient sequence.
* `ForMathlib.mFourierCoeff_ofCoeff`: its coefficients are the given sequence.
* `ForMathlib.ofCoeff_mFourierCoeff`: every `L²` function arises this way.
* `ForMathlib.integral_norm_sq_ofCoeff`: Parseval, `∫ |f|² = ∑ |c n|²`.
* `ForMathlib.integral_conj_mul_ofCoeff`: Parseval for inner products.
-/

namespace ForMathlib

open MeasureTheory UnitAddTorus
open scoped ComplexConjugate

variable {d : Type*} [Fintype d]

/-- The normalized Haar measure on the torus `(ℝ/ℤ)^d` (Lebesgue measure on the unit box), the
measure of Mathlib's `mFourierBasis` (see `integral_torusMeasure_eq_box`). -/
noncomputable def torusMeasure (d : Type*) [Fintype d] : Measure (UnitAddTorus d) :=
  Measure.pi fun _ => AddCircle.haarAddCircle

/-- `L²` of the torus for `torusMeasure`. -/
noncomputable abbrev TorusL2 (d : Type*) [Fintype d] := Lp ℂ 2 (torusMeasure d)

/-- The `L²` function on the torus whose Fourier coefficients are `c`. -/
noncomputable def ofCoeff (c : (d → ℤ) → ℂ) (hc : Summable fun n => ‖c n‖ ^ 2) : TorusL2 d :=
  mFourierBasis.repr.symm ⟨c, memℓp_gen (by simpa using hc)⟩

/-- `mFourierBasis` as a Hilbert basis of `TorusL2 d`: the same basis, with its measure written
as `torusMeasure d` so that it applies to elements of `TorusL2 d` without unfolding. -/
noncomputable def torusBasis : HilbertBasis (d → ℤ) ℂ (TorusL2 d) := mFourierBasis

theorem ofCoeff_eq_torusBasis_repr_symm (c : (d → ℤ) → ℂ) (hc : Summable fun n => ‖c n‖ ^ 2) :
    ofCoeff c hc = torusBasis.repr.symm ⟨c, memℓp_gen (by simpa using hc)⟩ := rfl

/-- The coefficients of `torusBasis` are the Fourier coefficients. -/
theorem torusBasis_repr (f : TorusL2 d) (n : d → ℤ) :
    torusBasis.repr f n = mFourierCoeff f n := mFourierBasis_repr f n

/-- The Fourier coefficients of `ofCoeff c` are `c`. -/
theorem mFourierCoeff_ofCoeff (c : (d → ℤ) → ℂ) (hc : Summable fun n => ‖c n‖ ^ 2) (n : d → ℤ) :
    mFourierCoeff (ofCoeff c hc) n = c n := by
  rw [← torusBasis_repr, ofCoeff_eq_torusBasis_repr_symm, LinearIsometryEquiv.apply_symm_apply]

/-- The Fourier coefficients of an `L²` function are square summable. -/
theorem summable_sq_mFourierCoeff (f : TorusL2 d) :
    Summable fun n => ‖mFourierCoeff f n‖ ^ 2 :=
  (hasSum_sq_mFourierCoeff f).summable

/-- Every `L²` function on the torus is `ofCoeff` of its Fourier coefficients. -/
theorem ofCoeff_mFourierCoeff (f : TorusL2 d) :
    ofCoeff (mFourierCoeff f) (summable_sq_mFourierCoeff f) = f := by
  apply torusBasis.repr.injective
  rw [ofCoeff_eq_torusBasis_repr_symm, LinearIsometryEquiv.apply_symm_apply]
  ext n
  exact (torusBasis_repr f n).symm

/-- `L²` functions with the same Fourier coefficients are equal. -/
theorem eq_of_mFourierCoeff_eq {f g : TorusL2 d} (h : ∀ n, mFourierCoeff f n = mFourierCoeff g n) :
    f = g := by
  rw [← ofCoeff_mFourierCoeff f, ← ofCoeff_mFourierCoeff g]
  simp only [funext h]

/-- **Parseval**: `∫ |f|² = ∑ |c n|²` for `f = ofCoeff c`. -/
theorem integral_norm_sq_ofCoeff (c : (d → ℤ) → ℂ) (hc : Summable fun n => ‖c n‖ ^ 2) :
    ∫ t, ‖ofCoeff c hc t‖ ^ 2 ∂torusMeasure d = ∑' n, ‖c n‖ ^ 2 := by
  have h : HasSum (fun n => ‖mFourierCoeff (ofCoeff c hc) n‖ ^ 2)
      (∫ t, ‖ofCoeff c hc t‖ ^ 2 ∂torusMeasure d) := hasSum_sq_mFourierCoeff (ofCoeff c hc)
  simp only [mFourierCoeff_ofCoeff] at h
  exact h.tsum_eq.symm

/-- **Parseval** for inner products: `∫ conj f · g = ∑ conj (c n) · (c' n)`. -/
theorem integral_conj_mul_ofCoeff (c c' : (d → ℤ) → ℂ) (hc : Summable fun n => ‖c n‖ ^ 2)
    (hc' : Summable fun n => ‖c' n‖ ^ 2) :
    ∫ t, conj (ofCoeff c hc t) * ofCoeff c' hc' t ∂torusMeasure d = ∑' n, conj (c n) * c' n := by
  have h : HasSum (fun n => conj (mFourierCoeff (ofCoeff c hc) n) *
      mFourierCoeff (ofCoeff c' hc') n)
      (∫ t, conj (ofCoeff c hc t) * ofCoeff c' hc' t ∂torusMeasure d) :=
    hasSum_prod_mFourierCoeff _ _
  simp only [mFourierCoeff_ofCoeff] at h
  exact h.tsum_eq.symm

/-- `ofCoeff` is additive. -/
theorem ofCoeff_add (c c' : (d → ℤ) → ℂ) (hc : Summable fun n => ‖c n‖ ^ 2)
    (hc' : Summable fun n => ‖c' n‖ ^ 2) (hcc' : Summable fun n => ‖(c + c') n‖ ^ 2) :
    ofCoeff (c + c') hcc' = ofCoeff c hc + ofCoeff c' hc' := by
  apply torusBasis.repr.injective
  rw [map_add]
  simp only [ofCoeff_eq_torusBasis_repr_symm, LinearIsometryEquiv.apply_symm_apply]
  ext n
  simp only [lp.coeFn_add, Pi.add_apply]

/-- `ofCoeff` is homogeneous. -/
theorem ofCoeff_smul (a : ℂ) (c : (d → ℤ) → ℂ) (hc : Summable fun n => ‖c n‖ ^ 2)
    (hac : Summable fun n => ‖(a • c) n‖ ^ 2) :
    ofCoeff (a • c) hac = a • ofCoeff c hc := by
  apply torusBasis.repr.injective
  rw [map_smul]
  simp only [ofCoeff_eq_torusBasis_repr_symm, LinearIsometryEquiv.apply_symm_apply]
  ext n
  simp only [lp.coeFn_smul, Pi.smul_apply]

/-- Fourier coefficients only depend on the almost-everywhere class of the function. -/
theorem mFourierCoeff_congr_ae {f g : UnitAddTorus d → ℂ} (h : f =ᵐ[torusMeasure d] g)
    (n : d → ℤ) : mFourierCoeff f n = mFourierCoeff g n := by
  unfold mFourierCoeff
  exact integral_congr_ae (h.mono fun t ht => by simp only [ht])

/-- `torusMeasure d` is Lebesgue measure on the unit box: integrals over the torus are integrals of
the periodized function over `(0,1]^d`. -/
theorem integral_torusMeasure_eq_box (f : UnitAddTorus d → ℂ) :
    ∫ t, f t ∂torusMeasure d =
      ∫ x in {x : d → ℝ | ∀ i, x i ∈ Set.Ioc 0 1}, f (fun i => (x i : UnitAddCircle)) := by
  have h := UnitAddTorus.integral_preimage f 0
  simp only [Pi.zero_apply, zero_add] at h
  exact h

end ForMathlib
