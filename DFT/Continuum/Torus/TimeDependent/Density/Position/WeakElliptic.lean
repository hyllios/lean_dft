/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis
-/
import DFT.Continuum.Torus.TimeDependent.Density.Position.EllipticDual
import DFT.Continuum.Torus.TimeDependent.Density.Literal.Section3

/-!
# The physical equation at the lower elliptic endpoint

## Main results

* `kAct_bessel_eq_iff_transpose` identifies the equation with H⁻² right-hand side from
  Lemma 3.2 with a transposed equation against every H² test. Statement pending approval.
-/

open ForMathlib

open QM.ManyBody.Torus

namespace DFT.Continuum.Torus.TimeDependent.Density

open ForMathlib QM.ManyBody.Torus

open MeasureTheory UnitAddTorus ForMathlib
open scoped ComplexConjugate

/-- An L² trial solves the Bessel-source equation of Lemma 3.2 exactly when testing against
each H² function gives the physical integral identity. This includes all H⁻² sources through
their L² Bessel preimages. -/
theorem kAct_bessel_eq_iff_transpose {D : ℕ} {ρ u : Fn D}
    (hρ : Summable fun m => (1 + kSq m) * ‖ρ m‖) (hr : IsReal ρ) (hu : MemL2 u)
    (F : TorusL2 (Fin D)) :
    kAct ρ u = (fun m => ((1 + kSq m : ℝ) : ℂ) * mFourierCoeff F m) ↔
      ∀ (v : Fn D) (hv : MemHs 2 v),
        (∫ x, conj (fnToL2 (kAct ρ v) (ke_kAct_bound hρ hv).1 x) * fnToL2 u hu x
          ∂torusMeasure (Fin D)) =
        ∫ x, conj (fnToL2 (fun m => ((1 + kSq m : ℝ) : ℂ) * v m) (paper_aux_oneSubLap hv).1 x) *
          F x ∂torusMeasure (Fin D) := by
  let b (v : Fn D) (m : Mom D) := ((1 + kSq m : ℝ) : ℂ) * v m
  have hp (v : Fn D) (hv : MemHs 2 v) :
      HasSum (fun m => conj (v m) * (((1 + kSq m : ℝ) : ℂ) * mFourierCoeff F m))
        (∫ x, conj (fnToL2 (b v) (paper_aux_oneSubLap hv).1 x) * F x ∂torusMeasure (Fin D)) := by
    apply (hasSum_prod_mFourierCoeff (fnToL2 (b v) (paper_aux_oneSubLap hv).1) F).congr_fun
    intro m
    change _ = conj (mFourierCoeff (fnToL2 (b v) (paper_aux_oneSubLap hv).1) m) * mFourierCoeff F m
    rw [mFourierCoeff_fnToL2]
    simp only [b, map_mul, Complex.conj_ofReal]
    ring
  constructor
  · intro h v hv
    have hK := hasSum_kAct_transpose hρ hr hu hv
    rw [h] at hK
    exact hK.unique (hp v hv)
  · intro h
    funext m
    let v : Fn D := fun n => if n = m then 1 else 0
    have hv : MemHs 2 v := summable_of_ne_finset_zero (s := {m}) (fun n hn => by
      simp only [Finset.mem_singleton] at hn
      simp [v, hn])
    have ht := (hasSum_kAct_transpose hρ hr hu hv).tsum_eq.trans
      ((h v hv).trans (hp v hv).tsum_eq.symm)
    simpa [v, apply_ite, ite_mul] using ht

end DFT.Continuum.Torus.TimeDependent.Density
