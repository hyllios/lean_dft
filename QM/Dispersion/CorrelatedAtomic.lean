/-
Copyright (c) 2026 lean_dft contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
import QM.Dispersion.CorrelatedPotential
import QM.Dispersion.HydrogenProduct

/-!
# Mixed shifted atomic energy of the correlated hydrogen trial

## Main results

* `hydrogen_mixed_atomic_energy` cancels the localized product–dipole mixed
  term in the six-dimensional atomic form by reflection of the first electron.
-/

namespace QM.Dispersion

open MeasureTheory HydrogenPair
open scoped RealInnerProductSpace
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "μ" => (Measure.prod (volume : Measure E) volume)

/-- The localized correction, before multiplication by the inverse cube of the separation. -/
noncomputable def localizedDipoleOrbital (R : ℝ) (n x y : E) : ℝ :=
  hydrogenProduct R x y * relativeDipoleTrial n trial (x,y)

/-- Polarization of the atomic two-electron form shifted by one Hartree. -/
noncomputable def shiftedAtomicMixedDensity (u v : E → E → ℝ) (p : E × E) : ℝ :=
  (⟪gradient (fun x => u x p.2) p.1, gradient (fun x => v x p.2) p.1⟫ +
   ⟪gradient (u p.1) p.2, gradient (v p.1) p.2⟫) / 2 +
    (1 - ‖p.1‖⁻¹ - ‖p.2‖⁻¹) * u p.1 p.2 * v p.1 p.2

private lemma gradient_reflect (f : E → ℝ) (x : E) :
    gradient (fun z => f (-z)) x = - gradient f (-x) := by
  have hd := fderiv_comp_smul (f := f) (x := x) (-1 : ℝ)
  simp only [neg_one_smul] at hd
  simp only [gradient, hd, map_neg]

private lemma gradient_negate (f : E → ℝ) (x : E) :
    gradient (fun z => -f z) x = -gradient f x := by
  simp only [gradient, fderiv_fun_neg, map_neg]

private lemma reflect_mixed {u v : E → E → ℝ}
    (hu : ∀ x y, u (-x) y = u x y) (hv : ∀ x y, v (-x) y = -v x y) (x y : E) :
    shiftedAtomicMixedDensity u v (-x,y) = -shiftedAtomicMixedDensity u v (x,y) := by
  have gu := gradient_reflect (fun z => u z y) (-x)
  have gv := gradient_reflect (fun z => v z y) (-x)
  simp only [hu, neg_neg] at gu
  simp only [hv, neg_neg, gradient_negate, neg_inj] at gv
  have gu' : u (-x) = u x := funext (hu x)
  have gv' : v (-x) = fun z => -v x z := funext (hv x)
  simp only [shiftedAtomicMixedDensity, gu, gv, gu', gv', gradient_negate, norm_neg,
    inner_neg_left, inner_neg_right]
  ring

private lemma relative_reflect (n : E) (p : Poly) (x y : E) :
    relativeDipoleTrial n p (-x,y) = -relativeDipoleTrial n p (x,y) := by
  induction p with
  | nil => simp [relativeDipoleTrial]
  | cons a p ih =>
    change _ + relativeDipoleTrial n p (-x,y) = -(_ + relativeDipoleTrial n p (x,y))
    rw [ih]
    simp only [norm_neg, hydrogenDipole, inner_neg_left, inner_neg_right]
    ring

/-- The product and the dipole correction have zero mixed shifted atomic
energy for every separation and axis. -/
theorem hydrogen_mixed_atomic_energy (R : ℝ) (n : E) :
    (∫ p, shiftedAtomicMixedDensity (hydrogenProduct R) (localizedDipoleOrbital R n) p ∂μ) = 0 := by
  let F := shiftedAtomicMixedDensity (hydrogenProduct R) (localizedDipoleOrbital R n)
  have hu (x y : E) : hydrogenProduct R (-x) y = hydrogenProduct R x y := by
    simp [hydrogenProduct, localizedSlater]
  have hv (x y : E) : localizedDipoleOrbital R n (-x) y = -localizedDipoleOrbital R n x y := by
    simp [localizedDipoleOrbital, hu, relative_reflect]
  let T := Prod.map (Neg.neg : E → E) (id : E → E)
  have hT : MeasurePreserving T μ μ :=
    (Measure.measurePreserving_neg (volume : Measure E)).prod (MeasurePreserving.id volume)
  have emb : MeasurableEmbedding T :=
    ((Homeomorph.neg E).prodCongr (Homeomorph.refl E)).measurableEmbedding
  have h := hT.integral_comp emb F
  have he (p : E × E) : F (T p) = -F p := reflect_mixed hu hv p.1 p.2
  simp_rw [he] at h
  rw [integral_neg] at h
  change (∫ p, F p ∂μ) = 0
  linarith

end QM.Dispersion
