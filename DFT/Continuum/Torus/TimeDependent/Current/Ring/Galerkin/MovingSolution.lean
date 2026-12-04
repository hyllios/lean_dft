/-
Copyright (c) 2026 Stefano Pittalis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefano Pittalis, Codex
-/
import DFT.Continuum.Torus.TimeDependent.Current.Ring.Galerkin.Reproduction

/-!
# Local current reproduction from a compatible moving-frame state

The state is obtained from the coupled spectral evolution. The scalar density
argument and the momentum equation identify its density and full current with
the prescribed translated fields.
-/

open QM.ManyBody.Torus QM.ManyBody.Torus.Ring

namespace DFT.Continuum.Torus.TimeDependent.Current.Ring

open DFT.Continuum.Torus.TDDFT QM.ManyBody.Torus
open DFT.Continuum.Torus.TDDFT.RingCurrent QM.ManyBody.Torus.Ring
open DFT.Continuum.Torus.TimeDependent.Density

open Complex Set Filter Topology ForMathlib UnitAddTorus MeasureTheory

variable {N : ℕ} [NeZero N] {fermionic : Bool} {ψ₀ : State N}
variable {J n n' n'' : ℝ → Field} {T c : ℝ}

private theorem Data.inputs_for_derivative (hd : Data fermionic ψ₀ J n n' n'' T c)
    {Jt : ℝ → Field} (dj : HasDerivHs 1 (fun t => mFourierCoeff (J t))
      (fun t => mFourierCoeff (Jt t)) T) :
    ∃ B ≥ 0, ∀ t ∈ Icc 0 T, ∀ s, ((Inputs.mk (mFourierCoeff (n t)) (mFourierCoeff (J t))
      (mFourierCoeff (Jt t))).translate s).Regular c B := by
  obtain ⟨v, _, dv, B, hB, reg⟩ := hd.uniform_inputs
  have jj r (hr : r ∈ Icc 0 T) := memHs_mono (by decide : 1 ≤ 3) (hd.current_cont.1 r hr)
  refine ⟨B, hB, fun t ht s => ?_⟩
  have eqn : mFourierCoeff (Jt t) = mFourierCoeff (v t) := funext fun k =>
    (uniqueDiffOn_Icc hd.T_pos t ht).eq_deriv _ (hasDerivWithinAt_coeff dj jj k t ht)
      (hasDerivWithinAt_coeff dv jj k t ht)
  rw [eqn]
  exact reg t ht s

/-- Existence and full current reproduction in the moving scalar frame from compatible
initial data. The physical laboratory target is recovered as j − 2aρ after translation. -/
theorem Data.moving_solution (hd : Data fermionic ψ₀ J n n' n'' T c) {w : Fn 1} (hw : VeeAssumption w)
    (x₀ : exchangeSector N 1 fermionic) (hx : MemH12 x₀.val) (hx₂ : MemHsN 2 x₀.val)
    (hunit : ‖x₀‖ = 1) (a₀ : ℝ) (hden : density x₀.val = mFourierCoeff (n 0))
    (hcur : paramagnetic x₀.val = mFourierCoeff (J 0) + (2*a₀) • mFourierCoeff (n 0)) :
    ∃ τ ∈ Ioc 0 T, ∃ x : ℝ → exchangeSector N 1 fermionic, ∃ p : ℝ → ℝ × ℝ, ∃ V : ℝ → Fn 1,
      let Φ := fun t => ((x t).val : Wf N 1)
      x 0 = x₀ ∧ p 0 = (a₀,0) ∧ (∀ t ∈ Icc 0 τ, ‖x t‖ = 1) ∧
      (∃ α : ℝ → ℝ, ContinuousOn α (Icc 0 τ) ∧ ∀ t ∈ Icc 0 τ,
        HasDerivWithinAt p (α t, -2*(p t).1) (Icc 0 τ) t) ∧
      InClass Φ τ ∧ ContH12 Φ τ ∧ AdmissiblePot V τ ∧ IsSolution w V x₀.val τ Φ ∧
      ∀ t ∈ Icc 0 τ, density (Φ t) = translateField (p t).2 (mFourierCoeff (n t)) ∧
        paramagnetic (Φ t) - (2*(p t).1) • density (Φ t) =
          translateField (p t).2 (mFourierCoeff (J t)) := by
  obtain ⟨Jt, jt, dj, τ, hτ, x, p, init, ip, unit, ca, deriv, _, _, _, cls, sol⟩ :=
    hd.penalized_flow hw x₀ hx hx₂ hunit a₀
  let u t := (Inputs.mk (mFourierCoeff (n t)) (mFourierCoeff (J t))
    (mFourierCoeff (Jt t))).translate (p t).2
  let a t := (p t).1
  let α t := (u t).rate w (a t) (x t).val
  let Φ t : Wf N 1 := (x t).val
  let V t := scalarDrive (u t).n (u t).J (u t).Jt w (a t) (Φ t)
  obtain ⟨B, hB, lab⟩ := hd.inputs_for_derivative dj
  have hu t (ht : t ∈ Icc 0 τ) : (u t).Regular c B := lab t ⟨ht.1, ht.2.trans hτ.2⟩ _
  have da t (ht : t ∈ Icc 0 τ) : HasDerivWithinAt a (α t) (Icc 0 τ) t :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (deriv t ht))
  have dd t (ht : t ∈ Icc 0 τ) : HasDerivWithinAt (fun s => (p s).2) (-2*a t) (Icc 0 τ) t :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (deriv t ht))
  obtain ⟨history, target⟩ := hd.moving_histories jt dj hτ.2 ca da dd
  have initu : u 0 = ⟨mFourierCoeff (n 0), mFourierCoeff (J 0), mFourierCoeff (Jt 0)⟩ := by
    simp only [u, ip, Inputs.translate_zero]
  have ia : a 0 = a₀ := congrArg Prod.fst ip
  have jc : paramagnetic x₀.val = (u 0).J + (2*a 0) • (u 0).n := by rw [initu, ia]; exact hcur
  have schema : DensityData N fermionic x₀.val (fun t => (u t).n)
      (fun t => (u t).movingDensityRate (a t)) (fun t => -dx ((u t).movingCurrentRate (a t) (α t))) τ c := by
    refine ⟨hτ.1, x₀.prop, hx₂, hx, ?_, history, fun t ht => (hu t ht).n_real,
      ?_, ?_, ?_, hd.c_pos, fun t ht => (hu t ht).floor⟩
    · have norm := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x₀.val
      have eqn : ‖x₀‖ ^ 2 = normL2SqN x₀.val := by simpa [normL2SqN] using norm
      simpa [hunit] using eqn.symm
    · intro t ht
      simpa [u, Inputs.translate, translateField, translationPhase, kComp, mFourierCoeff_zero_eq_integral]
        using hd.mass ⟨ht.1, ht.2.trans hτ.2⟩
    · rw [initu]; exact hden.symm
    · funext k
      have e := derivative_paramagnetic hx₂ k
      rw [jc] at e
      simp only [Inputs.movingDensityRate, dx, Pi.neg_apply, Pi.smul_apply, Pi.add_apply,
        Complex.real_smul] at *
      linear_combination -e
  obtain ⟨matchAll, mixed, pot, realSol⟩ := reproduce_moving_current hw hτ.1 hB hu cls sol schema target jc
  refine ⟨τ, hτ, x, p, V, init, ip, unit, ⟨α, ca, deriv⟩, cls, mixed, pot, realSol, ?_⟩
  intro t ht
  obtain ⟨dens, curr⟩ := matchAll t ht
  refine ⟨dens, ?_⟩
  change paramagnetic (Φ t) - (2*a t) • density (Φ t) = (u t).J
  rw [dens, curr, add_sub_cancel_right]

end DFT.Continuum.Torus.TimeDependent.Current.Ring
