/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import DFT.Continuum.Torus.Thermal.FormDomain

/-!
# Phase invariance of the interacting form

## Main results

* `phase_excess` proves invariance of the form under multiplication by the imaginary unit.
-/

noncomputable section

namespace DFT.Continuum.Torus.Thermal

open ForMathlib MeasureTheory UnitAddTorus DFT.Continuum.Torus.GroundState QM.ManyBody.Torus.Ring

variable {n : ℕ}

theorem phase_mass (a : FormDomain n) : spinMass (Complex.I • a) = spinMass a := by
  simp [spinMass, norm_smul]

private lemma phase_marginal {S : Type} [Fintype S] (u : S → TorusL2 (Fin (n+1))) :
    totalDensity (fun s => Complex.I • u s) =ᵐ[AddCircle.haarAddCircle] totalDensity u := by
  let P := Fin (n + 1) × S
  have H (p : P) := coordMarginal_congr p.1 (F := fun x => ‖(Complex.I • u p.2) x‖^2)
    (G := fun x => ‖u p.2 x‖^2) (by
      filter_upwards [Lp.coeFn_smul Complex.I (u p.2)] with x hx
      simp [hx])
  filter_upwards [ae_all_iff.mpr H] with x hx
  exact Finset.sum_congr rfl fun p _ => hx p

theorem phase_density (a : FormDomain n) :
    totalDensityRep (Complex.I • a).val (Complex.I • a).prop.1 =
      totalDensityRep a.val a.prop.1 := by
  let b := Complex.I • a
  have hd : densityPairing b.val b.val = densityPairing a.val a.val := by
    apply Lp.ext
    exact (densityPairing_self b.val).trans ((phase_marginal a.val).trans
      (densityPairing_self a.val).symm)
  exact densityEmbedding_injective ((densityEmbedding_diagonal b).trans
    (hd.trans (densityEmbedding_diagonal a).symm))

theorem phase_excess (W : RingInteraction n) (v : RingDual) (a : FormDomain n) :
    excessForm W v (Complex.I • a) (Complex.I • a) = excessForm W v a a := by
  rw [excessForm_apply, excessForm_apply, phase_density]
  have hg (b : FormDomain n) : spinorKinetic b.val b.prop.1 = ∑ j, ∑ s, ‖formGradient j s b‖^2 := rfl
  change _ + _ + _ - _ * spinMass (Complex.I • a) = _ + _ + _ - _ * spinMass a
  rw [phase_mass, hg, hg]
  simp [map_smulₛₗ, norm_smul, LinearMap.smul_apply, Complex.mul_re, Complex.mul_im]

end DFT.Continuum.Torus.Thermal
