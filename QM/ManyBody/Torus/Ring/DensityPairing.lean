/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.ManyBody.Torus.Ring.DensityIncrements
import Mathlib.MeasureTheory.Function.Holder

/-!
# Bilinear representation of the spin-summed ring density in L¹

## Main results

* `densityPairing` is a continuous real bilinear map on configuration-space spinors.
* `densityPairing_self` identifies its diagonal with the physical total density.
-/

noncomputable section

namespace QM.ManyBody.Torus.Ring

open MeasureTheory UnitAddTorus ForMathlib

variable {n : ℕ}

abbrev CircleL1 := Lp ℝ 1 (AddCircle.haarAddCircle (T := (1 : ℝ)))

private def marginalL (j : Fin (n + 1)) :
    Lp ℝ 1 (torusMeasure (Fin (n + 1))) →L[ℝ] CircleL1 := by
  let L : Lp ℝ 1 (torusMeasure (Fin (n + 1))) →ₗ[ℝ] CircleL1 :=
    { toFun := fun f => ((coord_int j (L1.integrable_coeFn f)).1).toL1 _
      map_add' := by
        intro f g
        apply Lp.ext
        refine (Integrable.coeFn_toL1 _).trans ((coordMarginal_congr j (Lp.coeFn_add f g)).trans ?_)
        refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
        filter_upwards [((insert_preserving j).integrable_comp_of_integrable
          (L1.integrable_coeFn f)).prod_right_ae,
          ((insert_preserving j).integrable_comp_of_integrable
            (L1.integrable_coeFn g)).prod_right_ae,
          (coord_int j (L1.integrable_coeFn f)).1.coeFn_toL1,
          (coord_int j (L1.integrable_coeFn g)).1.coeFn_toL1] with x hf hg ef eg
        simp only [Pi.add_apply, ef, eg]
        exact integral_add hf hg
      map_smul' := by
        intro c f
        apply Lp.ext
        refine (Integrable.coeFn_toL1 _).trans
          ((coordMarginal_congr j (Lp.coeFn_smul c f)).trans ?_)
        refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm
        filter_upwards [(coord_int j (L1.integrable_coeFn f)).1.coeFn_toL1] with x hx
        simp only [Pi.smul_apply, hx]
        exact integral_const_mul _ _ }
  refine L.mkContinuous 1 fun f => ?_
  rw [one_mul, L1.norm_eq_integral_norm f]
  change ‖((coord_int j (L1.integrable_coeFn f)).1.toL1 _)‖ ≤ _
  rw [L1.norm_of_fun_eq_integral_norm, ← (coord_int j (L1.integrable_coeFn f).norm).2]
  exact integral_mono ((coord_int j (L1.integrable_coeFn f)).1.norm)
    (coord_int j (L1.integrable_coeFn f).norm).1 fun x => norm_integral_le_integral_norm _

variable {S : Type} [Fintype S]

/-- Polarized spin-summed marginal. Its diagonal gives the density of a spinor. -/
def densityPairing :
    (S → TorusL2 (Fin (n + 1))) →L[ℝ] (S → TorusL2 (Fin (n + 1))) →L[ℝ] CircleL1 :=
  ∑ p : Fin (n + 1) × S,
    let eval := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => TorusL2 (Fin (n + 1))) p.2
    let B := (innerSL ℝ (E := ℂ)).holderL (torusMeasure (Fin (n + 1))) 2 2 1
    ((marginalL p.1).postcomp _).comp (B.bilinearComp eval eval)

theorem densityPairing_self (u : S → TorusL2 (Fin (n + 1))) :
    ⇑(densityPairing u u) =ᵐ[AddCircle.haarAddCircle] totalDensity u := by
  unfold densityPairing
  simp only [sum_apply]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have hex : totalDensity u = ∑ p : Fin (n + 1) × S,
      coordMarginal p.1 (fun x => ‖u p.2 x‖ ^ 2) := by
    funext x
    simp [totalDensity]
  rw [hex]
  apply eventuallyEq_sum
  intro p _
  change ⇑((marginalL p.1) _) =ᵐ[_] coordMarginal p.1 (fun x => ‖u p.2 x‖ ^ 2)
  refine ((coord_int p.1 (L1.integrable_coeFn _)).1.coeFn_toL1).trans (coordMarginal_congr _ ?_)
  exact ((innerSL ℝ (E := ℂ)).coeFn_holder (r := 1) (u p.2) (u p.2)).mono
    fun x hx => hx.trans (by
      change inner ℝ (u p.2 x) (u p.2 x) = _
      exact real_inner_self_eq_norm_sq (u p.2 x))

end QM.ManyBody.Torus.Ring
