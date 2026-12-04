/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import QM.ManyBody.Torus.Ring.GaugeCurrent
import QM.ManyBody.Torus.Position.Product

/-!
# Weak spatial derivatives under a change of vector potential

Products with the weak derivative of the vector field occur in the minimal
kinetic energy. Their Fourier coefficients can be differentiated in L¹ even
when the derivative of the multiplying field is only square-integrable.
-/

open DFT DFT.Continuum DFT.Continuum.Torus DFT.Continuum.Torus.TDDFT DFT.Continuum.Torus.TDDFT.RingCurrent

namespace QM.ManyBody.Torus.Ring

open Complex ForMathlib UnitAddTorus MeasureTheory Filter Set

variable {N : ℕ}

private theorem second_as_first {d : Type*} [Fintype d] [DecidableEq d] {i : d}
    {f g h : TorusL2 d} (d1 : HasWeakDerivMulti (Pi.single i 1) f g)
    (d2 : HasWeakDerivMulti (Pi.single i 2) f h) : HasWeakDeriv i g h := by
  rw [hasWeakDeriv_iff]
  intro n
  have e := (hasWeakDerivMulti_iff _ _ _).mp d2 n
  rw [((hasWeakDeriv_iff _ _ _).mp ((hasWeakDerivMulti_single _ _ _).mp d1)) n]
  rw [Finset.prod_eq_single i] at e
  · simpa [sq, mul_assoc] using e
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

private theorem tagged_integrable (b : TorusL2 (Fin 1)) (ψ : TorusL2 (Fin N × Fin 1)) (j : Fin N) :
    Integrable (fun y => b (proj j y) * ψ y) (torusMeasure (Fin N × Fin 1)) :=
  ((Lp.memLp b).comp_measurePreserving (measurePreserving_proj j)).integrable_mul (Lp.memLp ψ)

private theorem tagged_derivative_coeff {b db : TorusL2 (Fin 1)} {ψ dψ : TorusL2 (Fin N × Fin 1)} (j : Fin N)
    (hb : HasWeakDeriv 0 b db) (hψ : HasWeakDeriv (j,0) ψ dψ)
    (k : Fin N × Fin 1 → ℤ) :
    mFourierCoeff (fun y => db (proj j y) * ψ y + b (proj j y) * dψ y) k =
      (2 * Real.pi * I * k (j,0)) * mFourierCoeff (fun y => b (proj j y) * ψ y) k := by
  rw [mFourierCoeff_add_of_integrable (tagged_integrable db ψ j) (tagged_integrable b dψ j)]
  have lhs := (hasSum_proj_mul db ψ j k).add (hasSum_proj_mul b dψ j k)
  apply lhs.unique
  apply ((hasSum_proj_mul b ψ j k).mul_left (2 * Real.pi * I * k (j,0))).congr_fun
  intro l
  simp only [(hasWeakDeriv_iff _ _ _).mp hb, (hasWeakDeriv_iff _ _ _).mp hψ,
    Pi.sub_apply,blockMom,ite_true,Int.cast_sub]
  ring

/-- Differentiate a gradient written as a regular term plus i times a tagged
field and a wavefunction. The equality is in position space almost everywhere. -/
theorem tagged_gradient_deriv {b db : TorusL2 (Fin 1)} {u du z dz ψ dψ : TorusL2 (Fin N × Fin 1)} (j : Fin N)
    (hb : HasWeakDeriv 0 b db) (hu : HasWeakDeriv (j,0) u du)
    (hz : HasWeakDeriv (j,0) z dz) (hψ : HasWeakDeriv (j,0) ψ dψ)
    (form : ⇑u =ᵐ[torusMeasure (Fin N × Fin 1)] fun y => z y + I * (b (proj j y) * ψ y)) :
    ⇑du =ᵐ[torusMeasure (Fin N × Fin 1)] fun y =>
      dz y + I * (db (proj j y) * ψ y + b (proj j y) * dψ y) := by
  let μ := torusMeasure (Fin N × Fin 1)
  have hzint := integrable_torusL2 z
  have tag := tagged_integrable b ψ j
  have tagd : Integrable (fun y => db (proj j y) * ψ y + b (proj j y) * dψ y) μ := (tagged_integrable db ψ j).add (tagged_integrable b dψ j)
  apply ae_eq_of_mFourierCoeff_eq (integrable_torusL2 du)
    ((integrable_torusL2 dz).add (tagd.const_mul I))
  intro k
  have hform := mFourierCoeff_congr_ae form k
  change mFourierCoeff u k = mFourierCoeff (fun y => z y + I * (b (proj j y) * ψ y)) k at hform
  rw [mFourierCoeff_add_of_integrable hzint (tag.const_mul I),mFourierCoeff_const_mul'] at hform
  change mFourierCoeff du k = mFourierCoeff (fun y => dz y +
    I * (db (proj j y) * ψ y + b (proj j y) * dψ y)) k
  rw [mFourierCoeff_add_of_integrable (integrable_torusL2 dz) (tagd.const_mul I),
    mFourierCoeff_const_mul',tagged_derivative_coeff j hb hψ,
    (hasWeakDeriv_iff _ _ _).mp hu, (hasWeakDeriv_iff _ _ _).mp hz,hform]
  ring

/-- In one particle coordinate, the minimally coupled kinetic energy of the
transformed H² state equals the phase times the original kinetic energy.
The derivative of the reconstructed vector field occurs only as an L² field. -/
theorem gauge_kinetic_coordinate (χ β : C(UnitAddTorus (Fin 1), ℝ))
    (hχ : ∀ s, HasDerivAt (fun z => χ (coordinate z)) (β (coordinate s)) s)
    {b db A : TorusL2 (Fin 1)} {a : ℝ} (hb : HasWeakDeriv 0 b db)
    (br : ⇑b =ᵐ[torusMeasure (Fin 1)] fun x => (β x : ℂ))
    (form : ⇑A =ᵐ[torusMeasure (Fin 1)] fun x => (a : ℂ) + b x)
    {φ g gg : TorusL2 (Fin N × Fin 1)} (j : Fin N)
    (dg : HasWeakDerivMulti (Pi.single (j,0) 1) φ g)
    (dgg : HasWeakDerivMulti (Pi.single (j,0) 2) φ gg)
    (h2 : MemWs 2 (gaugeState χ φ)) :
    ∃ u du : TorusL2 (Fin N × Fin 1), HasWeakDerivMulti (Pi.single (j,0) 1) (gaugeState χ φ) u ∧
      HasWeakDerivMulti (Pi.single (j,0) 2) (gaugeState χ φ) du ∧
      ∀ᵐ y ∂torusMeasure (Fin N × Fin 1),
        -du y + 2*I*A (proj j y)*u y +
          (I*db (proj j y) + A (proj j y)^2)*gaugeState χ φ y =
        phaseMultiplier χ y * (-gg y + 2*I*(a : ℂ)*g y + (a : ℂ)^2*φ y) := by
  let M := phaseMultiplier (N := N) χ
  let ψ := gaugeState χ φ
  let z := gaugeState χ g
  obtain ⟨u,du1,uf⟩ := gaugeState_gradient χ β hχ j dg
  obtain ⟨du,du2⟩ := h2 (Pi.single (j,0) 2) (by simp)
  obtain ⟨dz,dz1,zf⟩ := gaugeState_gradient χ β hχ j
    ((hasWeakDerivMulti_single _ _ _).mpr (second_as_first dg dgg))
  have bp := (measurePreserving_proj (D := 1) j).quasiMeasurePreserving.ae_eq_comp br
  have ap := (measurePreserving_proj (D := 1) j).quasiMeasurePreserving.ae_eq_comp form
  have pv : ⇑ψ =ᵐ[torusMeasure (Fin N × Fin 1)] fun y => M y * φ y := gaugeState_ae χ φ
  have zv : ⇑z =ᵐ[torusMeasure (Fin N × Fin 1)] fun y => M y * g y := gaugeState_ae χ g
  have law : ⇑u =ᵐ[torusMeasure (Fin N × Fin 1)] fun y => z y + I * (b (proj j y) * ψ y) := by
    filter_upwards [uf,bp,pv,zv] with y h₁ h₂ h₃ h₄
    change b (proj j y) = (β (proj j y) : ℂ) at h₂
    rw [h₁,h₂,h₃,h₄]
    dsimp only [M]
    ring
  have second := tagged_gradient_deriv j hb (second_as_first du1 du2)
    ((hasWeakDerivMulti_single _ _ _).mp dz1) ((hasWeakDerivMulti_single _ _ _).mp du1) law
  refine ⟨u,du,du1,du2,?_⟩
  filter_upwards [second,zf,uf,pv,bp,ap] with y h₂ hz hu hψ hβ hA
  change b (proj j y) = (β (proj j y) : ℂ) at hβ
  change A (proj j y) = (a : ℂ) + b (proj j y) at hA
  change ψ y = M y * φ y at hψ
  change -du y + 2*I*A (proj j y)*u y + (I*db (proj j y) + A (proj j y)^2)*ψ y = _
  rw [h₂,hz,hA,hβ,hu,hψ]
  dsimp only [M]
  ring_nf
  simp [I_sq]
  ring

end QM.ManyBody.Torus.Ring
